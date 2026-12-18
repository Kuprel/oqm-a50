import Bound.Distance
import Bound.Contract

/-! A cut hiding seven terminals at cost six has a forced syndrome.
Two such sets with small union coincide. -/
namespace Bound
open Golay

theorem empty_count : bw emptyW = 0 := total_zero _ (fun _ => rfl)

theorem full_seven {s : Bits} (b : bw s = 7) {p : Pa} (tp : TargetPa p)
    (w : 0 < wt p) (h : ∀ i, s i = false → p i = off) :
    Zs p = s ∧ ConstCheck s true := by
  have le : wt p ≤ bw s := by
    apply total_le
    intro i
    cases e : s i with
    | false => rw [h i e]; decide
    | true => unfold active; cases ((p i).1 || (p i).2) <;> decide
  have x : Xs p = emptyW :=
    (minimal_zero _ tp.1).resolve_right (by have := X_le p; omega)
  have dist := target_distance _ tp w
  have same : bw (Zs p) = bw s := by
    have z : bw (Zs p) = wt p := by
      apply total_eq; intro i
      change (Zs p i).toNat = (Xs p i || Zs p i).toNat
      rw [x]; rfl
    omega
  have point (i : Wire) : (Zs p i).toNat ≤ (s i).toNat := by
    cases t : s i with
    | false => simp [Zs,h i t,off]
    | true => cases Zs p i <;> decide
  have eq : Zs p = s := by
    funext i
    have le' : over (wires.erase i) (fun j => (Zs p j).toNat) ≤
        over (wires.erase i) (fun j => (s j).toNat) :=
      sum_le (fun j _ => point j)
    unfold bw at same
    rw [total_erase i,total_erase i (fun j => (s j).toNat)] at same
    have u := point i
    cases e : Zs p i <;> cases d : s i <;> simp [e,d] at same u ⊢ <;> omega
  refine ⟨eq,?_⟩
  have k := orth_constant tp.2
  rw [eq] at k
  cases e : parity s 0 with
  | true => rw [e] at k; exact k
  | false =>
    rw [e] at k
    rcases minimal_zero s k with bad|bad
    · rw [bad,empty_count] at b; contradiction
    · omega

theorem seven_cut {ψ : Wave} {F : Family} (h : Strong ψ F) (r : exactRay ψ)
    {s : Bits} {z : Nat} (e : Enc F s z) (b : bw s = 7) (small : z ≤ 6) :
    ConstCheck s true ∧ 6 ≤ z := by
  obtain ⟨k,hk,c⟩ := e
  have pair (u v : Bits) (ne : u ≠ v) (o : outside F s u v) :
      Zs (joinP (F u) (F v)) = s ∧ ConstCheck s true := by
    obtain ⟨a,p⟩ := h u v ne
    apply full_seven b (eigen_target a r) p
    intro i hi
    simp [joinP,mix,o i hi,off]
  constructor
  · apply Classical.byContradiction
    intro bad
    have sz : 23 ≤ k := Code.size (c.imp (fun u v o => Classical.byContradiction
      (fun ne => bad (pair u v ne o).2)))
    omega
  · have someBit : ∃ i, s i = true := by
      apply Classical.byContradiction
      intro hn
      have zero : s = emptyW := by
        funext i
        cases t : s i with
        | false => rfl
        | true => exact False.elim (hn ⟨i,t⟩)
      rw [zero,empty_count] at b; contradiction
    obtain ⟨i,hi⟩ := someBit
    have inj : Code (k+1) (fun u v => u = v) := by
      apply (c.bit (fun u => (F u i).2)).imp
      rintro u v ⟨o,eq⟩
      apply Classical.byContradiction
      intro ne
      have t := congrFun (pair u v ne o).1 i
      simp [Zs,joinP,mix,eq,hi] at t
    have := inj.size
    omega

def cup (a b : Paint) : Paint := fun i => a i || b i
def cap (a b : Paint) : Paint := fun i => a i && b i

theorem same_seven {s t : Bits} (a : bw s = 7) (b : bw t = 7)
    (hs : ConstCheck s true) (ht : ConstCheck t true)
    (small : bw (fun i => s i || t i) ≤ 10) : bw (fun i => s i || t i) = 7 := by
  have u : dual (bx s t) := by intro i; rw [parity_add,hs i,ht i]; rfl
  let v := fun i => s i || t i
  have eq : bw (bx s t) + (bw s + bw t) = bw v + bw v := by
    unfold bw
    rw [← total_add,← total_add,← total_add]
    apply total_eq; intro i
    unfold v bx
    cases s i <;> cases t i <;> decide
  have sm : bw v ≤ 10 := small
  rcases minimal_zero _ u with zero|large
  · rw [zero] at eq
    have z := empty_count
    change bw v = 7; omega
  · omega

def covered (g : Net) (l : List V) (f : Paint) : Nat :=
  sum l (fun z => (f z).toNat) + touch g f

def Rigid (g : Net) (l : List V) : Prop :=
  (∀ f, covered g l f = 7 → 6 ≤ cut g f) ∧
  ∀ f t, covered g l f = 7 → covered g l t = 7 → cut g f ≤ 6 → cut g t ≤ 6 →
    covered g l (cup f t) ≤ 10 → covered g l (cup f t) = 7

theorem sameRigid {a b : Net} (h : Same a b) {l : List V}
    (r : Rigid a l) : Rigid b l := by
  unfold Rigid covered
  rw [← h.t,← h.c]
  exact r

/-- At a suppressed branch lift the disjunction of the two endpoint colors.
This selects every available output and commutes with unions. -/
theorem liftRigid {x y a b : V} {s t : Nat} {g : Net} {L : List V}
    (r : Rigid (branch x y a b s t g) (x::L))
    (ax : x ≠ a) (bx : x ≠ b) (ay : y ≠ a) (by' : y ≠ b)
    (dx : deg g x = 0) (dy : deg g y = 0) (nx : x ∉ L) (ny : y ∉ L) :
    Rigid (⟨a,b,1+s+t⟩::g) L := by
  let lift (f : Paint) : Paint := fun v =>
    if x = v ∨ y = v then f a || f b else f v
  have rule (f : Paint) :
      covered (branch x y a b s t g) (x::L) (lift f) = covered (⟨a,b,1+s+t⟩::g) L f ∧
      cut (branch x y a b s t g) (lift f) = cut (⟨a,b,1+s+t⟩::g) f := by
    have la : sum L (fun z => (lift f z).toNat) = sum L (fun z => (f z).toNat) := by
      apply sum_eq; intro z hz
      have xz : x ≠ z := by intro e; subst z; contradiction
      have yz : y ≠ z := by intro e; subst z; contradiction
      simp [lift,xz,yz]
    obtain ⟨co,_,tt⟩ := agree (g:=g) (f:=lift f) (t:=f) (by
      intro z hz
      have xz : x ≠ z := by intro e; subst z; omega
      have yz : y ≠ z := by intro e; subst z; omega
      simp [lift,xz,yz])
    have xx : lift f x = (f a || f b) := by simp [lift]
    have yy : lift f y = (f a || f b) := by simp [lift]
    have aa : lift f a = f a := by simp [lift,ax,ay]
    have bb : lift f b = f b := by simp [lift,bx,by']
    simp only [covered,branch,sum_cons,cut_cons,touch_cons,co,tt,la,xx,yy,aa,bb]
    cases f a <;> cases f b <;> simp [diff] <;> omega
  have cupEq (f h : Paint) : cup (lift f) (lift h) = lift (cup f h) := by
    funext v
    simp only [lift,cup]
    split
    · cases f a <;> cases f b <;> cases h a <;> cases h b <;> rfl
    · rfl
  constructor
  · intro f e
    rw [← (rule f).2]
    exact r.1 _ ((rule f).1.trans e)
  · intro f h ef eh b1 b2 w
    rw [← (rule (cup f h)).1,← cupEq] at w ⊢
    apply r.2 _ _ ((rule f).1.trans ef) ((rule h).1.trans eh) _ _ w
    · rw [(rule f).2]; exact b1
    · rw [(rule h).2]; exact b2

end Bound
