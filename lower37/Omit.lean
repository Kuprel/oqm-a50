import lower37.Route

namespace Bound.Short
open Golay
def flat (b : Bool) : Color := fun _ => b
def skipAt (n : Nat) : Color := fun i => decide (i ≠ n+1)
noncomputable def fixed (p : Color) : Nat := by
  classical
  exact (decide (∀ i, p i = true)).toNat
@[simp] theorem fixed_flat (b : Bool) : fixed (flat b) = b.toNat := by
  cases b <;> simp [fixed,flat]
@[simp] theorem fixed_skipAt (n : Nat) : fixed (skipAt n) = 0 := by
  have h : ¬ ∀ i, skipAt n i = true := fun t => by simpa [skipAt] using t (n+1)
  simp [fixed,h]
def missing (i : Nat) (p : Color) := (p 0 && !p i).toNat
def extra (i : Nat) (p : Color) := (p i && !p 0).toNat
def size (p : Color) := (p 0).toNat
structure Select (b : Bill) (n k m h c l : Nat) : Prop where
  cost : ∀ i, b (.inl i) = c
  size_eq : b (.inr size) = h
  fixed_le : m * b (.inr fixed) + h ≤ m * h + l
  sub : ∀ i, b (.inr (extra i)) = 0
  miss : ∀ i, b (.inr (missing i)) ≤ 1
  outside : ∀ i, i ≤ n ∨ n+k < i → b (.inr (missing i)) = 0

theorem Select.add {b d : Bill} {n k j m h c l h' c' l' : Nat}
    (u : Select b n k m h c l) (v : Select d (n+k) j m h' c' l') :
    Select (b ⊕ₙ d) n (k+j) m (h+h') (c+c') (l+l') := by
  constructor
  · intro i; simp [plus,u.cost,v.cost]
  · simp [plus,u.size_eq,v.size_eq]
  · simp only [plus,Nat.mul_add]; have := u.fixed_le; have := v.fixed_le; omega
  · intro i; simp [plus,u.sub,v.sub]
  · intro i
    by_cases e : i ≤ n+k
    · simp [plus,v.outside i (.inl e),u.miss]
    · simp [plus,u.outside i (.inr (by omega)),v.miss]
  · intro i hi; simp [plus,u.outside i (by omega),v.outside i (by omega)]

theorem crossing (w n m h : Nat) (v : w ≤ 2) (t : w ≤ m) (small : h ≤ w) :
    ∃ b, Path (flat true) (flat false) w b ∧ Select b n 1 m h 1 0 := by
  have sub : (w = 0 ∧ h = 0) ∨ (w = 1 ∧ h = 0) ∨ (w = 1 ∧ h = 1) ∨
      (w = 2 ∧ h = 0) ∨ (w = 2 ∧ h = 1) ∨ (w = 2 ∧ h = 2) := by omega
  rcases sub with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨_,.none,?_⟩
    constructor <;> simp [cost,diff,flat]
  · refine ⟨_,.one (flat false),?_⟩
    constructor <;> simp [cost,wire,plus,size,missing,extra,diff] <;> (try simp [flat]) <;> omega
  · refine ⟨_,.one (skipAt n),?_⟩
    constructor <;> simp [cost,wire,plus,size,missing,extra,diff] <;>
      (try simp [flat,skipAt]) <;> intros <;> first | omega | (rename_i i; by_cases eq : i = n+1 <;> simp [eq])
  · refine ⟨_,.two (flat false) (flat false),?_⟩
    constructor <;> simp [cost,wire,plus,size,missing,extra,diff] <;> (try simp [flat]) <;> omega
  · refine ⟨_,.two (skipAt n) (flat false),?_⟩
    constructor <;> simp [cost,wire,plus,size,missing,extra,diff] <;>
      (try simp [flat,skipAt]) <;> intros <;> first | omega | (rename_i i; by_cases eq : i = n+1 <;> simp [eq])
  · refine ⟨_,.two (flat true) (skipAt n),?_⟩
    constructor <;> simp [cost,wire,plus,size,missing,extra,diff] <;>
      (try simp [flat,skipAt]) <;> intros <;> first | omega | (rename_i i; by_cases eq : i = n+1 <;> simp [eq])

theorem constant (w n m : Nat) (v : w ≤ 2) (u : Bool) :
    ∃ b, Path (flat u) (flat u) w b ∧ Select b n 1 m (if u then w else 0) 0
      (if u then w else 0) := by
  rcases show w = 0 ∨ w = 1 ∨ w = 2 by omega with rfl|rfl|rfl
  · refine ⟨_,.none,?_⟩
    constructor <;> simp [blank]
  · refine ⟨_,.one (flat u),?_⟩
    cases u <;> constructor <;> simp [wire,size,extra,missing] <;> (try simp [flat]) <;> omega
  · refine ⟨_,.two (flat u) (flat u),?_⟩
    cases u <;> constructor <;> simp [wire,size,extra,missing,plus,blank] <;> (try simp [flat]) <;> omega

theorem piece (m w n h : Nat) (u v : Bool) (le : w ≤ 2) (mx : w ≤ m)
    (lo : (if u && v then w else 0) ≤ h) (hi : h ≤ (if u || v then w else 0)) :
    ∃ b, Path (flat u) (flat v) w b ∧
      Select b n 1 m h (diff u v) (if u && v then w else 0) := by
  cases u <;> cases v <;> simp [diff] at lo hi ⊢
  · subst h; exact constant w n m le false
  · obtain ⟨b,k,s⟩ := crossing w n m h le mx hi
    exact ⟨b,k.rev,s⟩
  · exact crossing w n m h le mx hi
  · have := Nat.le_antisymm hi lo; subst h; exact constant w n m le true

theorem interval (m n h : Nat) (g : Net) (f : Paint) (le : ∀ e ∈ g, e.w ≤ 2)
    (mx : ∀ e ∈ g, e.w ≤ m) (lo : inside g f ≤ h) (hi : h ≤ touch g f) :
    ∃ b, Run (fun x => flat (f x)) g b ∧
      Select b n g.length m h (cut g f) (inside g f) := by
  induction g generalizing n h with
  | nil =>
    have : h = 0 := Nat.eq_zero_of_le_zero hi
    subst h
    refine ⟨_,.nil,?_⟩
    constructor <;> simp [blank,cut,inside]
  | cons e g ih =>
    let l := if f e.u && f e.v then e.w else 0
    let u := if f e.u || f e.v then e.w else 0
    let a := max l (h - touch g f)
    have lu : l ≤ u := by unfold l u; cases f e.u <;> cases f e.v <;> simp
    have it : inside g f ≤ touch g f := by
      apply sum_le; intro e _
      cases f e.u <;> cases f e.v <;> simp
    change l + inside g f ≤ h at lo
    change h ≤ u + touch g f at hi
    have la : l ≤ a := Nat.le_max_left _ _
    have au : a ≤ u := by unfold a; omega
    obtain ⟨b,p,k⟩ := piece m e.w n a _ _ (le e List.mem_cons_self)
      (mx e List.mem_cons_self) la au
    obtain ⟨d,q,t⟩ := ih (n+1) (h-a) (fun e z => le _ (List.mem_cons_of_mem _ z))
      (fun e z => mx _ (List.mem_cons_of_mem _ z)) (by unfold a; omega) (by unfold a; omega)
    refine ⟨_,.cons p q,?_⟩
    have z := k.add t
    rw [Nat.add_comm 1,show a + (h-a) = h by unfold a; omega] at z
    exact z

variable {F : Family} {ψ : Wave} {g : Net}

theorem restrict (strong : Strong ψ F) (exact' : exactRay ψ) (r : Routes F g [])
    (le : ∀ e ∈ g, e.w ≤ 2) (m : Nat) (mx : ∀ e ∈ g, e.w ≤ m)
    (f : Paint) (h : Nat) (lo : inside g f ≤ h) (hi : h ≤ touch g f) :
    (∃ s, bw s = h ∧ Enc F s (cut g f)) ∧
    (cut g f + 2 ≤ h → h ≤ 10 → m*8+h ≤ m*h + inside g f) := by
  obtain ⟨b,p,k⟩ := interval m 0 h g f le mx lo hi
  have z := r _ _ p
  rw [leaves_nil,zero_plus] at z
  obtain ⟨s,enc,counts⟩ := z
  simp only [k.cost] at enc
  have base : bw (fun j => s j 0) = h := (counts size).trans k.size_eq
  refine ⟨⟨_,base,enc 0⟩,?_⟩
  intro gap small
  classical
  let core : Bits := fun j => decide (∀ i, s j i = true)
  have eight : 8 ≤ bw core := by
    apply keep_eight strong exact' (enc 0) (by omega) (by omega)
    intro j _ hj
    simp only [core,decide_eq_false_iff_not] at hj
    obtain ⟨i,hi⟩ := Classical.not_forall.mp hj
    refine ⟨_,_,?_,Bool.eq_false_iff.mpr hi,enc i,?_⟩
    · intro a ha
      have zz := (counts (extra i)).trans (k.sub i)
      rw [total_erase a] at zz
      simp [extra,ha] at zz
      exact zz.1
    · have lost := Nat.le_trans (Nat.le_of_eq (counts (missing i))) (k.miss i)
      have bound : bw (fun j => s j 0) ≤ bw (fun j => s j i) +
          total (fun j => missing i (s j)) := by
        unfold bw
        rw [← total_add]
        apply total_le; intro a
        simp only [missing]; cases s a 0 <;> cases s a i <;> decide
      omega
  change 8 ≤ total (fun j => fixed (s j)) at eight
  rw [counts] at eight
  have := Nat.mul_le_mul_left m eight
  have := k.fixed_le
  omega

/-- If a cut hides at least two more outputs than it costs, its
individually indispensable outputs must contain an even word. -/
theorem local_gap (strong : Strong ψ F) (ray : exactRay ψ) (r : Routes F g [])
    (c : Core g) (f : Paint) (gap : cut g f + 2 ≤ touch g f)
    (lt : cut g f ≤ 8) (sm : inside g f ≤ cut g f + 2) :
    16 ≤ cut g f + 2 + inside g f := by
  have := (restrict strong ray r c.maxW 2 c.maxW f _ sm gap).2 (Nat.le_refl _) (by omega)
  omega

end Bound.Short
#print axioms Bound.Short.local_gap
