import Proof.Lemmas.Eigen
import Proof.Lemmas.Barrier

namespace Golay

def Orth (z : Bits) := ∀ s, dual s → dot z s = false
def TargetPa (p : Pa) := dual (Xs p) ∧ Orth (Zs p)

theorem dual_empty : dual emptyW := by
  intro j
  simp [parity,emptyW]

theorem eigen_target {ψ : Wave} {p : Pa} (h : Eigen ψ p) (v : exactRay ψ) : TargetPa p := by
  obtain ⟨a,ne,eq⟩ := v
  obtain ⟨f,hf,ep⟩ := h
  have w0 := (eq emptyW).1 dual_empty
  have zero : sh p (Xs p) = emptyW := by funext i; simp [sh,Xs,emptyW]
  have full : sh p emptyW = Xs p := by funext i; simp [sh,Xs,emptyW]
  have dx : dual (Xs p) := by
    apply Classical.byContradiction
    intro hn
    have z := ep (Xs p)
    rw [zero,w0,(eq _).2 hn,hf.zero] at z
    apply ne
    rw [z]; cases dot (Zs p) (Xs p) <;> rfl
  have fix : f a = a := by
    have z := ep emptyW
    rw [full,(eq _).1 dx,w0,dot_empty] at z
    exact z.symm
  refine ⟨dx,?_⟩
  intro w hw
  have z := ep w
  rw [(eq w).1 hw,fix] at z
  cases hd : dot (Zs p) w with
  | false => rfl
  | true =>
    rw [hd] at z
    change ψ (sh p w) = negA a at z
    exfalso
    apply ne
    by_cases dh : dual (sh p w)
    · rw [(eq _).1 dh] at z
      have x := congrArg Prod.fst z
      have y := congrArg Prod.snd z
      simp only [negA] at x y
      apply Prod.ext <;> simp only <;> omega
    · rw [(eq _).2 dh] at z
      have x := congrArg Prod.fst z
      have y := congrArg Prod.snd z
      simp only [negA] at x y
      apply Prod.ext <;> simp only <;> omega

theorem four_rows {s : List Local} {a b c d : Layer}
    (ha : a.valid) (hb : b.valid) (hc : c.valid) (hd : d.valid)
    (v : exactRay (output ⟨s,[a,b,c,d]⟩)) (p : Pa) (h : ∀ i, (p i).1 = false) :
    TargetPa (fourP s a b c d p) :=
  eigen_target (eigen_round (eigen_round (eigen_round (eigen_round
    (eigen_locals (eigen_initial p h) s) ha) hb) hc) hd) v

def vacant : Layer := ⟨[],[]⟩

theorem pad_vacant (ψ : Wave) (l : List Layer) (n : Nat) :
    (l ++ List.replicate n vacant).foldl applyLayer ψ = l.foldl applyLayer ψ := by
  rw [List.foldl_append]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldl_cons]; exact ih

theorem no_four_of_obstruction (obs : Obstruction TargetPa) : ¬ Can 4 := by
  rintro ⟨⟨s,l⟩,len,hv,he⟩
  change l.length ≤ 4 at len
  let k := l ++ List.replicate (4-l.length) vacant
  have hk : k.length = 4 := by rw [List.length_append,List.length_replicate]; omega
  have vk : ∀ x ∈ k, Layer.valid x := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · exact hv x h
    · rw [(List.mem_replicate.mp h).2]
      exact List.nodup_nil
  have ek : exactRay (output ⟨s,k⟩) := by
    change exactRay (k.foldl applyLayer (s.foldl applyLocal initial))
    unfold k
    rw [pad_vacant]
    exact he
  clear_value k
  obtain _|⟨a,k⟩ := k
  · simp at hk
  obtain _|⟨b,k⟩ := k
  · simp at hk
  obtain _|⟨c,k⟩ := k
  · simp at hk
  obtain _|⟨d,k⟩ := k
  · simp at hk
  have nil : k = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hk
    omega
  subst k
  have va := vk a (by simp)
  have vb := vk b (by simp)
  have vc := vk c (by simp)
  have vd := vk d (by simp)
  exact depth_barrier obs s a b c d va vb vc vd
    (fun i => four_rows va vb vc vd ek (zAt i) (fun _ => rfl))
    (fun i j => four_rows va vb vc vd ek (joinP (zAt i) (zAt j)) (fun _ => rfl))
end Golay
