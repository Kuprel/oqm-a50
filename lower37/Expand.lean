import lower37.Density
namespace Bound.Short
open Golay
variable {g : Net} {l : List V} {F : Family}

theorem shortcut {u v z : Color} {a b : Bill}
    (p : Path u z 1 a) (q : Path z v 1 b) :
    ∃ d, Path u v 2 d ∧ (∀ i, d (.inl i) ≤ a (.inl i) + b (.inl i)) ∧
      ∀ f, d (.inr f) = a (.inr f) + b (.inr f) := by
  cases p with | one i =>
    cases q with | one j =>
      refine ⟨_,.two i j,?_,?_⟩
      · intro k
        have t : diff (i k) (j k) ≤ diff (i k) (z k) + diff (z k) (j k) := by
          cases i k <;> cases j k <;> cases z k <;> decide
        simp only [plus,cost,wire]; omega
      · intro k; simp [plus,cost,wire]

theorem split_routes {x y : V} (r : Routes F (⟨x,y,2⟩::g) []) (z : V) :
    Routes F (⟨x,z,1⟩::⟨z,y,1⟩::g) [] := by
  intro f b h
  cases h with | cons p q =>
    cases q with | cons a t =>
      obtain ⟨d,p',le,eq⟩ := shortcut p a
      have k := r f _ (.cons p' t)
      simp only [leaves_nil,zero_plus] at k ⊢
      obtain ⟨s,e,m⟩ := k
      refine ⟨s,?_,?_⟩
      · intro i
        obtain ⟨n,hn,c⟩ := e i
        refine ⟨n,?_,c⟩
        have := le i; simp only [plus] at hn ⊢; omega
      · intro i; rw [m]; simp only [plus,eq]; omega

structure Field (F : Family) (g : Net) (l : List V) : Prop where
  nd : l.Nodup
  ends : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l
  rt : Routes F g []
  le : ∀ e ∈ g, e.w ≤ 2
  wt : mass g = 23
  count : l.length + 13 = g.length
  degrees : ∀ x ∈ l, deg g x = 3 ∨ (deg g x = 2 ∧ plainEnds g x = 0)
  cheap : 3 * doubles g + sum l (smallWeight g) ≤ 7

theorem reorderField {t : Net} (h : Field F g l) (p : g.Perm t) : Field F t l := by
  have k := samePerm p
  have e : plainEnds g = plainEnds t := funext fun _ => sum_perm p _
  have a : smallWeight g = smallWeight t := by unfold smallWeight; rw [e,k.d]
  have b : doubles g = doubles t := sum_perm p _
  refine ⟨h.nd,fun _ z => h.ends _ (p.mem_iff.mpr z),fun f _ z => h.rt f _ (z.perm p),
    k.maxW.mp h.le,k.wt.symm.trans h.wt,h.count.trans p.length_eq,?_,?_⟩
  · rw [← k.d,← e]; exact h.degrees
  · rw [← a,← b]; exact h.cheap

theorem newVertex (l : List V) : ∃ z, z ∉ l := by
  refine ⟨l.sum+1,fun he => ?_⟩
  have h := single_term he id
  simp [sum] at h; omega

theorem subdivide {x y : V} (h : Field F (⟨x,y,2⟩::g) l) {z : V} (hz : z ∉ l) :
    Field F (⟨x,z,1⟩::⟨z,y,1⟩::g) (z::l) := by
  let t : Net := ⟨x,z,1⟩::⟨z,y,1⟩::g
  let u : Net := ⟨x,y,2⟩::g
  have xy : x ∈ l ∧ y ∈ l := h.ends _ List.mem_cons_self
  have de (i : V) (hi : i ∈ l) : deg t i = deg u i := by
    have ne : i ≠ z := by intro e; subst i; contradiction
    simp [t,u,hit_ne ne]; omega
  have pl : plainEnds t = plainEnds u := by funext i; simp [t,u,plainEnds]
  have absent : deg u z = 0 ∧ plainEnds u z = 0 := by
    constructor <;> rw [← sum0 u] <;> apply sum_eq <;> intro e he <;>
      have a : z ≠ e.u := fun eq => hz (eq ▸ (h.ends _ he).1)
      <;> have b : z ≠ e.v := fun eq => hz (eq ▸ (h.ends _ he).2)
      <;> simp [hit_ne a,hit_ne b]
  have dz : deg t z = 2 := by
    have eq := absent.1
    simp only [u,t,deg_cons,hit_self] at eq ⊢; omega
  have pz : plainEnds t z = 0 := pl ▸ absent.2
  refine ⟨List.nodup_cons.mpr ⟨hz,h.nd⟩,?_,split_routes h.rt z,?_,?_,?_,?_,?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · simp [xy]
    · simp [xy]
    · have := h.ends e (List.mem_cons_of_mem _ he); simp [this]
  · intro e he; simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact (by decide : 1 ≤ 2)
    · exact (by decide : 1 ≤ 2)
    · exact h.le e (List.mem_cons_of_mem _ he)
  · have := h.wt; simp only [mass_cons] at this ⊢; omega
  · have := h.count; simp only [List.length_cons] at this ⊢; omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact .inr ⟨dz,pz⟩
    · change deg t i = 3 ∨ deg t i = 2 ∧ plainEnds t i = 0
      rw [de i hi,pl]; exact h.degrees i hi
  · have eq : sum l (smallWeight t) = sum l (smallWeight u) := by
      apply sum_eq; intro i hi; unfold smallWeight; rw [pl,de i hi]
    have val : smallWeight t z = 3 := by simp [smallWeight,dz,pz]
    change 3 * doubles t + sum (z::l) (smallWeight t) ≤ 7
    rw [sum_cons,eq,val]
    have eq' : doubles u = doubles t + 1 := by simp [u,t,doubles,twiceW,Nat.add_comm]
    have c : 3 * doubles u + sum l (smallWeight u) ≤ 7 := h.cheap
    omega

theorem expand (h : Field F g l) : ∃ t v, Field F t v ∧ ∀ e ∈ t, e.w ≤ 1 := by
  suffices ∀ n, ∀ a b, Field F a b → doubles a = n →
      ∃ t v, Field F t v ∧ ∀ e ∈ t, e.w ≤ 1 from this _ _ _ h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b k cn
    by_cases ex : ∃ e ∈ a, e.w = 2
    · obtain ⟨⟨x,y,w⟩,he,hw⟩ := ex
      change w = 2 at hw; subst w
      have p := List.perm_cons_erase he
      obtain ⟨z,hz⟩ := newVertex b
      have t := subdivide (reorderField k p) hz
      refine ih _ ?_ _ _ t rfl
      unfold doubles at cn ⊢; rw [sum_perm p] at cn
      simp [twiceW] at cn ⊢; omega
    · exact ⟨a,b,k,fun e he => by
        have ne : e.w ≠ 2 := fun eq => ex ⟨e,he,eq⟩
        have := k.le e he; omega⟩

end Bound.Short
#print axioms Bound.Short.expand
