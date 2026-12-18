import Proof.Lemmas.Affine

/-!
A checkable obstruction to preparing the Golay target with a subsequence of a
specified CNOT list. The local Cliffords at the two ends are unrestricted.
The support propagation overestimates both X and Z by ignoring cancellations.
-/
namespace Prune
open Golay

abbrev Mask := Nat × Nat
def send (m : Nat) (a b : Wire) :=
  m ||| (if m.testBit a.val then 2^b.val else 0)

def step (m : Mask) (p : Pair) : Mask := (send m.1 p.1 p.2, send m.2 p.2 p.1)

def fits (m : Mask) (p : Pa) :=
  ∀ i : Wire, ((p i).1 = true → m.1.testBit i.val = true) ∧
              ((p i).2 = true → m.2.testBit i.val = true)

theorem keep {m : Nat} {a b i : Wire} (h : m.testBit i.val = true) :
    (send m a b).testBit i.val = true := by simp [send,Nat.testBit_or,h]

theorem add {m : Nat} {a b : Wire} (h : m.testBit a.val = true) :
    (send m a b).testBit b.val = true := by
  unfold send
  rw [Nat.testBit_or,if_pos h,Nat.testBit_two_pow]
  simp

theorem fits.skip {m : Mask} {p : Pa} (h : fits m p) (e : Pair) :
    fits (step m e) p :=
  fun i => ⟨fun a => keep ((h i).1 a),fun b => keep ((h i).2 b)⟩

theorem fits.hit {m : Mask} {p : Pa} (h : fits m p) (a b : Wire) :
    fits (step m (a,b)) (cxP p (a,b)) := by
  intro i
  by_cases u : i = a
  · subst i
    simp only [cxP, if_true,ctrl]
    refine ⟨fun x => keep ((h a).1 x), ?_⟩
    intro z
    cases y : (p b).2
    · rw [y,Bool.xor_false] at z
      exact keep ((h a).2 z)
    · exact add ((h b).2 y)
  by_cases v : i = b
  · subst i
    simp only [cxP,if_neg u, if_true,targ]
    refine ⟨?_,fun z => keep ((h b).2 z)⟩
    intro x
    cases y : (p a).1
    · rw [y,Bool.false_xor] at x
      exact keep ((h b).1 x)
    · exact add ((h a).1 y)
  simpa only [cxP,if_neg u,if_neg v] using h.skip (a,b) i

theorem spread {m : Mask} {p : Pa} {g G : List Pair}
    (s : g.Sublist G) (h : fits m p) : fits (G.foldl step m) (gatesP p g) := by
  induction s generalizing p m with
  | slnil => exact h
  | cons e _ ih => exact ih (h.skip e)
  | cons_cons e _ ih => exact ih (h.hit e.1 e.2)

/-- Every bit outside the mask vanishes. -/
def confined (m : Nat) (w : Bits) := ∀ i : Wire, m.testBit i.val = false → w i = false

theorem intersect {m : Nat} {w : Bits} (h : confined m w) (r : Nat) :
    form w (m &&& r) = form w r := by
  unfold form dot
  apply xorOn_congr
  intro i _
  simp only [bitsOf,Nat.testBit_and]
  cases t : m.testBit i.val
  · simp [h i t]
  · simp

abbrev Rule := Wire × Fin 12 × Fin 12 × Fin 12 × Fin 12
def mixRows (s : Rule) : Nat :=
  let (_,a,b,c,d) := s
  (3189 <<< a.val) ^^^ (3189 <<< b.val) ^^^ (3189 <<< c.val) ^^^ (3189 <<< d.val)

theorem mix_clear {w : Bits} {v : Bool} (h : ConstCheck w v) (s : Rule) :
    form w (mixRows s) = false := by
  have e (j : Fin 12) : form w (3189 <<< j.val) = v :=
    (parity_dot w j).symm.trans (h j)
  obtain ⟨i,a,b,c,d⟩ := s
  simp only [mixRows,form_xor,e]
  cases v <;> rfl

def strip (m : Nat) : List Rule → Bool
  | [] => m == 0
  | s::l => (m &&& mixRows s == 2^s.1.val) && strip (m ^^^ 2^s.1.val) l

theorem vanish {w : Bits} {v : Bool} {m : Nat} {l : List Rule}
    (h : ConstCheck w v) (hw : confined m w) (ok : strip m l = true) : w = emptyW := by
  induction l generalizing m with
  | nil =>
    have e : m = 0 := by simpa [strip] using ok
    subst m
    exact funext fun i => hw i (Nat.zero_testBit _)
  | cons s l ih =>
    simp only [strip,Bool.and_eq_true,beq_iff_eq] at ok
    have eq : w s.1 = false := by
      rw [← form_unit w s.1, ← ok.1,intersect hw]
      exact mix_clear h s
    apply ih _ ok.2
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_two_pow] at hi
    by_cases e : s.1.val = i.val
    · exact (Fin.ext e : s.1 = i) ▸ eq
    · apply hw
      simpa [e] using hi

def clean (g : List Pair) : Prop := ∀ e ∈ g, e.1 ≠ e.2

theorem carry {ψ : Wave} {p : Pa} {g : List Pair} (v : clean g)
    (h : Eigen ψ p) (nz : p ≠ fun _ => off) :
    Eigen (g.foldl applyCX ψ) (gatesP p g) ∧ gatesP p g ≠ fun _ => off := by
  induction g generalizing ψ p with
  | nil => exact ⟨h,nz⟩
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    have n : a ≠ b := v (a,b) List.mem_cons_self
    apply ih (fun e he => v _ (List.mem_cons_of_mem _ he)) (eigen_CX h n)
    intro z
    have rev : cxP (cxP p (a,b)) (a,b) = p := by
      funext i
      by_cases u : i=a
      · subst i; simp [cxP,ctrl,targ,Ne.symm n]
      by_cases t : i=b
      · subst i; simp [cxP,ctrl,targ,u]
      simp [cxP,u,t]
    apply nz
    rw [← rev,z]
    funext i
    simp [cxP,off,ctrl,targ]

def prepare (s : List Local) (g : List Pair) (t : List Local) : Wave :=
  t.foldl applyLocal (g.foldl applyCX (s.foldl applyLocal initial))

abbrev Witness := Wire × List Rule

def test (G : List Pair) (c : Witness) : Bool :=
  let m := 2^c.1.val
  let f := G.foldl step (m,m)
  strip (f.1 ||| f.2) c.2

theorem impossible {G g : List Pair} {c : Witness} (sub : g.Sublist G)
    (valid : clean g) (ok : test G c = true) (s t : List Local) :
    ¬ exactRay (prepare s g t) := by
  intro solution
  let i := c.1
  let p := localsP (zAt i) s
  have wt0 : wt (fun _ => off) = 0 := total_zero _ (fun _ => rfl)
  have nonzero : p ≠ fun _ => off := by
    intro he
    have k : wt p = 1 := (locals_wt _ _).trans (zAt_wt i)
    rw [he,wt0] at k; contradiction
  have ep : Eigen (s.foldl applyLocal initial) p :=
    eigen_locals (eigen_initial (zAt i) (fun _ => rfl)) _
  obtain ⟨e,u⟩ := carry valid ep nonzero
  let q := localsP (gatesP p g) t
  have target : TargetPa q := eigen_target (eigen_locals e t) solution
  have inside : Inside (fun j => j=i) p := by
    apply locals_in
    intro j hj
    simp [zAt,off,hj]
  let m := 2^i.val
  let f := G.foldl step (m,m)
  have inc : fits (m,m) p := by
    intro j
    by_cases eq : j=i
    · subst j; simp [m]
    simp [inside j eq,off]
  have out : Inside (fun j => (f.1 ||| f.2).testBit j.val = true) q := by
    apply locals_in
    intro j hj
    have h := spread sub inc j
    simp only [Nat.testBit_or,Bool.or_eq_true] at hj
    apply Prod.ext
    · exact Bool.eq_false_iff.mpr (fun z => hj (Or.inl (h.1 z)))
    · exact Bool.eq_false_iff.mpr (fun z => hj (Or.inr (h.2 z)))
  have cx : confined (f.1 ||| f.2) (Xs q) :=
    fun j hj => congrArg Prod.fst (out j (by simp [hj]))
  have cz : confined (f.1 ||| f.2) (Zs q) :=
    fun j hj => congrArg Prod.snd (out j (by simp [hj]))
  have ax := vanish (w:=Xs q) (v:=false) (l:=c.2) target.1 cx ok
  have az := vanish (l:=c.2) (orth_constant target.2) cz ok
  have empty : q = fun _ => off :=
    funext fun j => Prod.ext (congrFun ax j) (congrFun az j)
  have wtq : wt (gatesP p g) = 0 := (locals_wt _ t).symm.trans ((congrArg wt empty).trans wt0)
  apply u
  funext j
  rw [wt,total_erase j] at wtq
  have z : active (gatesP p g j) = 0 := Nat.eq_zero_of_add_eq_zero_right wtq
  exact (show ∀ a : Axis, active a = 0 → a = off by decide) _ z


theorem omission {α : Type} {g G : List α} (s : g.Sublist G) (h : g.length < G.length) :
    ∃ i, i < G.length ∧ g.Sublist (G.eraseIdx i) := by
  induction s with
  | slnil => exact False.elim ((Nat.lt_irrefl 0) h)
  | cons e sub _ => exact ⟨0, by simp, by simpa using sub⟩
  | cons_cons e sub ih =>
    obtain ⟨k,hk,inc⟩ := ih (Nat.lt_of_succ_lt_succ h)
    exact ⟨k+1,Nat.succ_lt_succ hk,by rw [List.eraseIdx_cons_succ]; exact inc.cons_cons e⟩

def audit (G : List Pair) (cs : List Witness) : Bool :=
  G.all (fun e => decide (e.1 ≠ e.2)) &&
  (List.range G.length).all (fun k =>
    match cs[k]? with
    | some c => test (G.eraseIdx k) c
    | none => false)

/-- One witness per omitted gate covers all strictly shorter subsequences. -/
theorem minimal {G g : List Pair} {cs : List Witness} (ok : audit G cs = true)
    (sub : g.Sublist G) (s t : List Local) (sol : exactRay (prepare s g t)) :
    g = G := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true] at ok
  have cle : clean g := by
    intro e he
    exact of_decide_eq_true (ok.1 _ (sub.subset he))
  by_cases len : g.length < G.length
  · obtain ⟨k,hk,inc⟩ := omission sub len
    have testk := ok.2 k (List.mem_range.mpr hk)
    cases h : cs[k]? with
    | none => simp [h] at testk
    | some c =>
      simp only [h] at testk
      exact False.elim (impossible (c:=c) inc cle testk s t sol)
  · exact sub.eq_of_length_le (Nat.le_of_not_gt len)

end Prune
