import Proof.Lemmas.Linear

namespace Golay

theorem X_le (p : Pa) : bw (Xs p) ≤ wt p := by
  have le : ∀ a : Axis, a.1.toNat ≤ active a := by decide
  exact total_le fun i => le (p i)

theorem Z_le (p : Pa) : bw (Zs p) ≤ wt p := by
  have le : ∀ a : Axis, a.2.toNat ≤ active a := by decide
  exact total_le fun i => le (p i)

theorem target_distance (p : Pa) (t : TargetPa p) (w : 0 < wt p) : 7 ≤ wt p := by
  rcases minimal_zero _ t.1 with x|x
  · rcases minimal_word _ _ (orth_constant t.2) with z|z
    · have h : wt p = 0 := by
        apply total_zero
        intro i
        change (Xs p i || Zs p i).toNat = 0
        rw [x,z]; rfl
      omega
    · exact Nat.le_trans z (Z_le p)
  · exact Nat.le_trans (show 7 ≤ 8 from by decide) (Nat.le_trans x (X_le p))

def MonoPa (p : Pa) : Prop := ∃ a : Axis, ∀ i, p i = off ∨ p i = a

theorem target_mono (p : Pa) (t : TargetPa p) (w : wt p ≤ 10) : MonoPa p := by
  have u : ∀ a : Axis, a.1 = false → a = off ∨ a = (false,true) := by decide
  have v : ∀ a : Axis, a.2 = false → a = off ∨ a = (true,false) := by decide
  have f : ∀ a : Axis, (a.1 ^^ a.2) = false → a = off ∨ a = (true,true) := by decide
  rcases minimal_zero _ t.1 with x|x
  · exact ⟨(false,true),fun i => u _ (congrFun x i)⟩
  rcases minimal_word _ _ (orth_constant t.2) with z|z
  · exact ⟨(true,false),fun i => v _ (congrFun z i)⟩
  rcases minimal_word _ _ (const_sum t) with xz|xz
  · exact ⟨(true,true),fun i => f _ (congrFun xz i)⟩
  · have eq : bw (Xs p) + bw (Zs p) + bw (bx (Xs p) (Zs p)) = 2 * wt p := weight_bits p
    omega

theorem distinct_mono_weight {p q : Pa} (hp : MonoPa p) (hq : MonoPa q) (h : 0 < clash p q) :
    wt p + wt q = mass p q + clash p q := by
  obtain ⟨a,pa⟩ := hp
  obtain ⟨b,qb⟩ := hq
  have ne : a ≠ b := by
    intro e
    subst b
    have eq : ∀ s t r : Axis, (s = off ∨ s = r) → (t = off ∨ t = r) → cross s t = 0 := by decide
    have u : clash p q = 0 := total_zero _ (fun i => eq _ _ _ (pa i) (qb i))
    omega
  have eq : ∀ a b x y : Axis, a ≠ b → (x = off ∨ x = a) → (y = off ∨ y = b) →
      active x + active y = occupied x y + cross x y := by decide
  unfold wt mass clash
  rw [← total_add, ← total_add]
  exact total_eq (fun i => eq a b _ _ ne (pa i) (qb i))

theorem target_conflict (p q : Pa) (tp : TargetPa p) (tq : TargetPa q)
    (wp : 0 < wt p) (wq : 0 < wt q) (lp : wt p ≤ 10) (lq : wt q ≤ 10)
    (h : 0 < clash p q) : 15 ≤ mass p q + clash p q := by
  rw [← distinct_mono_weight (target_mono p tp lp) (target_mono q tq lq) h]
  have a := target_distance p tp wp
  have b := target_distance q tq wq
  rcases minimal_zero _ tp.1 with x|x
  · rcases minimal_zero _ tq.1 with y|y
    · have z : clash p q = 0 := by
        apply total_zero
        intro i
        change ((Xs p i && Zs q i) ^^ (Zs p i && Xs q i)).toNat = 0
        simp [x,y,emptyW]
      omega
    · have := X_le q; omega
  · have := X_le p; omega

theorem golay_obstruction : Obstruction TargetPa := ⟨target_distance,target_conflict⟩

theorem no_four : ¬ Can 4 := no_four_of_obstruction golay_obstruction
end Golay
