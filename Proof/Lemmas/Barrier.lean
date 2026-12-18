import Proof.Lemmas.Block

/-! A target-independent depth obstruction on 23 wires. A two-dimensional
space of input stabilizers, chosen after seeing just the first two matchings,
cannot satisfy the two endpoint conditions below. -/
namespace Golay

structure Obstruction (T : Pa → Prop) : Prop where
  distance : ∀ p, T p → 0 < wt p → 7 ≤ wt p
  colors : ∀ p q, T p → T q → 0 < wt p → 0 < wt q →
    wt p ≤ 10 → wt q ≤ 10 → 0 < clash p q → 15 ≤ mass p q + clash p q

def lastTwo (c d : Layer) (p : Pa) : Pa := roundP (roundP p c) d
def lastThree (b c d : Layer) (p : Pa) : Pa := lastTwo c d (roundP p b)
def fourP (s : List Local) (a b c d : Layer) (p : Pa) : Pa :=
  lastThree b c d (roundP (localsP p s) a)

theorem lastThree_join (b c d : Layer) (p q : Pa) :
    lastThree b c d (joinP p q) = joinP (lastThree b c d p) (lastThree b c d q) := by
  simp only [lastThree,lastTwo,roundP_join]

theorem step_wt (l : Layer) (v : l.valid) (p : Pa) :
    wt (roundP p l) ≤ 2*wt p ∧ wt p ≤ 2*wt (roundP p l) :=
  ⟨(round_flow l v p p).1,(round_flow l v p p).2.1⟩

theorem final_min {T : Pa → Prop} (s : Obstruction T)
    {b c d : Layer} (vb : b.valid) (vc : c.valid) (vd : d.valid)
    {p : Pa} (w : 0 < wt p) (t : T (lastThree b c d p)) :
    2 ≤ wt (roundP p b) ∧ 7 ≤ wt (lastThree b c d p) := by
  have wb := step_wt b vb p
  have wc := step_wt c vc (roundP p b)
  have wd := step_wt d vd (roundP (roundP p b) c)
  unfold lastThree lastTwo at *
  have h := s.distance _ t (by omega)
  omega

theorem impossible_stats {T : Pa → Prop} (s : Obstruction T) (p q : Pa)
    (tp : T p) (tq : T q) (tr : T (joinP p q))
    (wp : 7 ≤ wt p) (wq : 7 ≤ wt q) (wr : 7 ≤ wt (joinP p q))
    (hi : mass p q + clash p q ≤ 14)
    (lo : mass p q ≤ 10 + clash p q) : False := by
  have eq := weight_triple p q
  have h : 0 < clash p q := by omega
  have sm : (wt p ≤ 10 ∧ wt q ≤ 10) ∨ (wt p ≤ 10 ∧ wt (joinP p q) ≤ 10) ∨
      (wt q ≤ 10 ∧ wt (joinP p q) ≤ 10) := by omega
  rcases sm with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have := s.colors p q tp tq (by omega) (by omega) a b h
    omega
  · have k := s.colors p _ tp tr (by omega) (by omega) a b (by rw [clash_pr]; exact h)
    rw [mass_pr,clash_pr] at k
    omega
  · have k := s.colors q _ tq tr (by omega) (by omega) a b (by rw [clash_qr]; exact h)
    rw [mass_qr,clash_qr] at k
    omega

theorem bell_finish {T : Pa → Prop} (s : Obstruction T)
    {b c d : Layer} (vb : b.valid) (vc : c.valid) (vd : d.valid)
    {i : Wire} (idle : i ∉ ends b.gates) (p q : Pa)
    (ini : mass p q = 2 ∧ clash p q = 2 ∧ occupied (p i) (q i) = 1)
    (tp : T (lastThree b c d p)) (tq : T (lastThree b c d q))
    (tr : T (lastThree b c d (joinP p q)))
    (wp : 7 ≤ wt (lastThree b c d p)) (wq : 7 ≤ wt (lastThree b c d q))
    (wr : 7 ≤ wt (lastThree b c d (joinP p q))) : False := by
  rw [lastThree_join] at tr wr
  have i₂ := (idle_flow b vb i idle p q).2
  have i₃ := (round_flow c vc (roundP p b) (roundP q b)).2.2
  have i₄ := (round_flow d vd (roundP (roundP p b) c) (roundP (roundP q b) c)).2.2
  apply impossible_stats s _ _ tp tq tr wp wq wr
  all_goals unfold lastThree lastTwo
  all_goals omega

theorem first_pos (s : List Local) (a : Layer) (v : a.valid) (i : Wire) :
    0 < wt (firstRow s a i) := by
  have t := (step_wt a v (localsP (zAt i) s)).2
  rw [locals_wt,zAt_wt] at t
  unfold firstRow
  omega

theorem depth_barrier {T : Pa → Prop} (obs : Obstruction T)
    (s : List Local) (a b c d : Layer)
    (va : a.valid) (vb : b.valid) (vc : c.valid) (vd : d.valid)
    (rows : ∀ i, T (fourP s a b c d (zAt i)))
    (sums : ∀ i j, T (fourP s a b c d (joinP (zAt i) (zAt j)))) : False := by
  obtain ⟨i,idle⟩ := spare_wire b vb
  let p := firstRow s a i
  have tp : T (lastThree b c d p) := rows i
  have wp := final_min obs vb vc vd (p:=p) (first_pos s a va i) tp
  by_cases h : i ∈ ends a.gates
  · obtain ⟨j,ne,_,cl⟩ := closed_pair va h
    let q := firstRow s a j
    have tq : T (lastThree b c d q) := rows j
    have wq := final_min obs vb vc vd (p:=q) (first_pos s a va j) tq
    have tr : T (lastThree b c d (joinP p q)) := by
      have f := sums i j
      rw [fourP,localsP_join,roundP_join] at f
      exact f
    have z := zAt_pair i j ne.symm
    have rp : 0 < wt (joinP p q) := by
      have u := (step_wt a va (localsP (joinP (zAt i) (zAt j)) s)).2
      rw [locals_wt,z.1,localsP_join,roundP_join] at u
      change 2 ≤ 2 * wt (joinP p q) at u
      omega
    have wr := final_min obs vb vc vd rp tr
    have even : clash p q % 2 = 0 := by
      have u := (round_flow a va (localsP (zAt i) s) (localsP (zAt j) s)).2.2.2.2.2
      rw [locals_clash,z.2] at u
      exact u
    have hp : Inside (fun x => x = j ∨ x = i) p := first_in s (.inr rfl) cl
    have hq : Inside (fun x => x = j ∨ x = i) q := first_in s (.inl rfl) cl
    have init := bell_start vb ne idle p q hp hq even wp.1 wq.1 wr.1
    exact bell_finish obs vb vc vd idle p q init tp tq tr wp.2 wq.2 wr.2
  · have hp : Inside (fun x => x = i) p := first_in s rfl (closed_idle h)
    have singleton : wt p = active (p i) :=
      total_single i _ (by intro j hj; rw [hp j hj]; rfl)
    have cap : ∀ x : Axis, active x ≤ 1 := by decide
    have k := cap (p i)
    have z := (idle_flow b vb i idle p p).1
    omega

end Golay
