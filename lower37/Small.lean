import lower37.Omit
import lower37.Localized

namespace Bound.Short
open Golay

/-- An elementary maximization principle for finite scores. -/
theorem best {α : Type} (P : α → Prop) (f : α → Nat) (n : Nat)
    (some : ∃ a, P a) (bd : ∀ a, P a → f a ≤ n) :
    ∃ a, P a ∧ ∀ x, P x → f x ≤ f a := by
  induction n with
  | zero =>
    obtain ⟨a,pa⟩ := some
    exact ⟨a,pa,fun x px => by have := bd x px; omega⟩
  | succ n ih =>
    by_cases eq : ∃ a, P a ∧ f a = n+1
    · obtain ⟨a,pa,ha⟩ := eq; exact ⟨a,pa,fun x px => by rw [ha]; exact bd x px⟩
    apply ih; intro x px
    have ne : f x ≠ n+1 := fun h => eq ⟨x,px,h⟩
    have := bd x px; omega

structure Graph (g : Net) (l : List V) : Prop where
  c : Core g
  r : Rigid g []
  nd : l.Nodup
  ends : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l
  deg3 : ∀ x ∈ l, deg g x = 3
  gap : ∀ f, cut g f + 2 ≤ touch g f → cut g f ≤ 8 → inside g f ≤ cut g f + 2 →
    16 ≤ cut g f + 2 + inside g f
  seven : ∀ f, inside g f ≤ 7 → 7 ≤ touch g f → 6 ≤ cut g f

def num (l : List V) (f : Paint) := sum l (fun x => (f x).toNat)
def few (n : Nat) := if 4 ≤ n then 1 else 0

variable {g : Net} {l : List V}
theorem graph (c : Core g) (r : Rigid g []) {ψ : Wave} {F : Family}
    (s : Strong ψ F) (e : exactRay ψ) (rt : Routes F g []) :
    ∃ l, Graph g l := by
  obtain ⟨v,nd,z⟩ := vertices g
  let l := v.filter (fun x => 0 < deg g x)
  refine ⟨l,c,r,nd.filter _,?_,?_,local_gap s e rt c,?_⟩
  · intro a ha
    have := ends_pos ha
    simp [l,(z a ha).1,(z a ha).2,this]
  · intro x hx; simp [l] at hx
    rcases c.cubic x with h|h <;> omega
  · intro f lo hi
    obtain ⟨t,ht,enc⟩ := (restrict s e rt c.maxW 2 c.maxW f 7 lo hi).1
    by_cases k : cut g f ≤ 6
    · exact (seven_cut s e enc ht k).2
    · omega

theorem short (G : Graph g l) (f : Paint) (small : num l f ≤ 6)
    (low : cut g f ≤ num l f + 2) : touch g f ≤ cut g f + few (num l f) := by
  have a := Localized.weighted G.c G.r l G.nd G.ends f
  have b := Localized.inside_le G.c G.r l G.nd G.ends f
  change 7 * inside g f + 15 * touch g f ≤ 21 * num l f + _ at a
  change 22 * inside g f ≤ 21 * num l f + _ at b
  by_cases k : cut g f ≤ 5
  · have h : touch g f ≤ 6 := by
      have := G.seven f; omega
    have b := G.c.safe f
    simp only [sum_nil,Nat.zero_add] at b
    have it : inside g f ≤ touch g f := by
      apply sum_le; intro e _
      cases f e.u <;> cases f e.v <;> simp
    omega
  have z := G.gap f
  unfold few; split <;> omega

def addV (u : Paint) (x : V) : Paint := fun y => if y = x then true else u y

theorem grow_count (l : List V) (nd : l.Nodup) {x : V} (mem : x ∈ l)
    (u : Paint) (no : u x = false) : num l (addV u x) = num l u + 1 := by
  have eq : (fun y => (addV u x y).toNat) = fun y => (u y).toNat + hit y x := by
    funext y; by_cases h : y = x
    · subst y; simp [addV,no]
    · simp [addV,h,hit_ne h]
  simp only [num,eq,sum_linear,select_sum l nd]; simp [sel,mem]

theorem cost_grow (u : Paint) (x : V) (no : u x = false) :
    cut g (addV u x) + 2 * sum (ports g x) (fun p => (u p.1).toNat) ≤
      cut g u + deg g x := by
  rw [ports_add]; simp only
  induction g with
  | nil => exact Nat.le_refl _
  | cons e g ih =>
    rw [cut_cons,sum_cons,cut_cons,deg_cons]
    have a : diff (addV u x e.u) (addV u x e.v) +
        2*(hit x e.u * (u e.v).toNat + hit x e.v * (u e.u).toNat) ≤
        diff (u e.u) (u e.v) + (hit x e.u + hit x e.v) := by
      by_cases k : x = e.u <;> by_cases j : x = e.v
      · simp [← k,← j,addV,diff,no]
      · simp [← k,addV,diff,no,Ne.symm j,hit_ne j]; cases u e.v <;> decide
      · simp [← j,addV,diff,no,Ne.symm k,hit_ne k]; cases u e.u <;> decide
      · simp [addV,Ne.symm k,Ne.symm j,hit_ne j,hit_ne k]
    omega

theorem single_term {α : Type} {a : α} {l : List α} (h : a ∈ l) (f : α → Nat) :
    f a ≤ sum l f := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp h with rfl|t
    · omega
    · have := ih t; omega

theorem few_add {a b : Nat} (h : a+b ≤ 6) : few a + few b ≤ few (a+b) := by
  unfold few; (repeat' split) <;> omega

theorem sum0 {α : Type} (l : List α) : sum l (fun _ => 0) = 0 := by induction l <;> simp_all

theorem linear {α : Type} (l : List α) (f h : α → Nat) :
    sum l (fun x => f x + h x) = sum l f + sum l h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum_cons,ih]; omega

theorem small_cut (G : Graph g l) (f : Paint) (small : num l f ≤ 6) :
    touch g f ≤ cut g f + few (num l f) := by
  suffices ∀ n, ∀ v : Paint, num l v = n → n ≤ 6 →
      touch g v ≤ cut g v + few n by exact this _ _ rfl small
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v vn ns
    by_cases lc : cut g v ≤ num l v + 2
    · rw [← vn]; exact short G v (by omega) lc
    let P := fun u : Paint => (∀ x, u x = true → v x = true) ∧ cut g u ≤ num l u + 2
    have start : P (fun _ => false) := by
      simp [P,cut,diff,sum0]
    have le (u : Paint) (h : P u) : num l u ≤ n := by
      rw [← vn]; apply sum_le
      intro x _
      cases a : u x
      · simp
      · simp [h.1 x a]
    obtain ⟨u,h,mx⟩ := best P (num l) n ⟨_,start⟩ le
    have locked (x : V) (mem : x ∈ l) (yes : v x = true) (no : u x = false) :
        0 < num l u ∧ ∀ p ∈ ports g x, u p.1 = false := by
      have eq := grow_count l G.nd mem u no
      have cost := cost_grow (g:=g) u x no
      have large : num l (addV u x) + 2 < cut g (addV u x) := by
        apply Nat.lt_of_not_ge; intro w
        apply Nat.not_le_of_gt (show num l u < num l (addV u x) by omega)
        apply mx _ ⟨?_,w⟩
        intro y hy; unfold addV at hy
        split at hy
        · subst y; assumption
        · exact h.1 _ hy
      have := G.deg3 x mem
      have := h.2
      constructor
      · by_cases a : num l u = 0
        · have z (y) (hy : y ∈ l) : u y = false := by
            have m := single_term hy (fun z => (u z).toNat)
            change (u y).toNat ≤ num l u at m
            cases hh : u y <;> simp [hh,a] at m ⊢
          have zz : cut g u = 0 := by
            rw [← sum0 g]
            apply sum_eq; intro e he
            rw [z _ (G.ends _ he).1,z _ (G.ends _ he).2]; rfl
          omega
        · omega
      · intro p hp
        have m := single_term hp (fun q => (u q.1).toNat)
        change (u p.1).toNat ≤ _ at m
        cases z : u p.1
        · rfl
        · rw [z] at m; simp only [Bool.toNat_true] at m; omega
    let w : Paint := fun x => v x && !u x
    have recCount : num l u + num l w = n := by
      rw [← vn]; unfold num; rw [← sum_linear]; apply sum_eq
      intro x _
      cases a : u x <;> simp [w,a,show u x = true → v x = true from h.1 x]
    have cost : cut g v = cut g u + cut g w ∧ touch g v = touch g u + touch g w := by
      unfold cut touch
      rw [← linear,← linear]
      have eq (e : Edge) (he : e ∈ g) :
          (u e.u = false ∧ u e.v = false) ∨ (w e.u = false ∧ w e.v = false) := by
        have a (b : w e.u = true) : u e.v = false := by
          simp [w] at b
          exact (locked _ (G.ends _ he).1 b.1 b.2).2 (e.v,e.w)
            (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
        have b (a : w e.v = true) : u e.u = false := by
          simp [w] at a
          exact (locked _ (G.ends _ he).2 a.1 a.2).2 (e.u,e.w)
            (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
        cases ha : w e.u with
        | true => exact .inl ⟨(show v e.u = true ∧ u e.u = false by simpa [w] using ha).2,a ha⟩
        | false =>
          cases hb : w e.v with
          | true => exact .inl ⟨b hb,(show v e.v = true ∧ u e.v = false by simpa [w] using hb).2⟩
          | false => exact .inr ⟨rfl,rfl⟩
      have union (x) : v x = (u x || w x) := by
        cases a : u x <;> simp [w,a]; exact h.1 x a
      constructor <;> apply sum_eq <;> intro e he <;> rw [union e.u,union e.v] <;>
        rcases eq e he with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,diff]
    have pos : 0 < num l u := by
      by_cases ex : ∃ x ∈ l, v x = true ∧ u x = false
      · obtain ⟨x,mem,y,z⟩ := ex; exact (locked x mem y z).1
      have z := (agree (g:=g) (f:=v) (t:=u) (by
        intro x hx
        have mem : x ∈ l := by
          by_cases hh : x ∈ l
          · exact hh
          have eq : deg g x = 0 := by
            rw [← sum0 g]; apply sum_eq; intro e he
            rw [hit_ne (show x ≠ e.u from fun h => hh (h ▸ (G.ends e he).1)),
                hit_ne (show x ≠ e.v from fun h => hh (h ▸ (G.ends e he).2))]
          omega
        cases a : u x
        · exact Bool.eq_false_iff.mpr fun b => ex ⟨_,mem,b,a⟩
        · exact h.1 x a)).1
      have := h.2; omega
    have a := short G u (by omega) h.2
    have b := ih _ (by show num l w < n; omega) w rfl (by omega)
    have c := few_add (a:=num l u) (b:=num l w) (by omega)
    rw [recCount] at c
    omega

end Bound.Short
#print axioms Bound.Short.small_cut
