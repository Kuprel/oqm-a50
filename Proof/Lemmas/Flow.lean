import Proof.Lemmas.Counts

/-! Each gate block contributes a bound on the union of two supports and on
the number of places where their local factors anticommute. The bounds add
over disjoint blocks. A wire known to be idle gives an explicit saving. -/
namespace Golay

def Flow (u m d v n e : Nat) : Prop :=
  v ≤ 2*u ∧ u ≤ 2*v ∧ n ≤ 2*m ∧ n + e ≤ 2*m + d ∧ n + d ≤ 2*m + e ∧ e%2 = d%2
instance flowDec (u m d v n e : Nat) : Decidable (Flow u m d v n e) := by
  unfold Flow; infer_instance

theorem flow_add {u m d v n e a b c x y z : Nat} (h : Flow u m d v n e) (k : Flow a b c x y z) :
    Flow (u+a) (m+b) (d+c) (v+x) (n+y) (e+z) := by
  unfold Flow at *
  omega

theorem flow_stay (u m d : Nat) : Flow u m d u m d := by unfold Flow; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem flow_gate : ∀ a b c d : Axis,
    Flow (active a + active b) (occupied a c + occupied b d) (cross a c + cross b d)
      (active (ctrl a b) + active (targ a b))
      (occupied (ctrl a b) (ctrl c d) + occupied (targ a b) (targ c d))
      (cross (ctrl a b) (ctrl c d) + cross (targ a b) (targ c d)) := by decide

theorem oneP_stat (p q : Pa) (o : Local) (i : Wire) :
    let a := oneP p o i
    let b := oneP q o i
    active a = active (p i) ∧ occupied a b = occupied (p i) (q i) ∧
      cross a b = cross (p i) (q i) := by
  have hh : ∀ a b : Axis, active (hAxis a) = active a ∧
      occupied (hAxis a) (hAxis b) = occupied a b ∧ cross (hAxis a) (hAxis b) = cross a b := by
    decide
  have hs : ∀ a b : Axis, active (sAxis a) = active a ∧
      occupied (sAxis a) (sAxis b) = occupied a b ∧ cross (sAxis a) (sAxis b) = cross a b := by
    decide
  cases o with
  | h j =>
    simp only [oneP]
    split
    · exact hh _ _
    · exact ⟨rfl,rfl,rfl⟩
  | s j =>
    simp only [oneP]
    split
    · exact hs _ _
    · exact ⟨rfl,rfl,rfl⟩

theorem local_stat (p q : Pa) (l : List Local) (i : Wire) :
    active (localsP p l i) = active (p i) ∧
    occupied (localsP p l i) (localsP q l i) = occupied (p i) (q i) ∧
    cross (localsP p l i) (localsP q l i) = cross (p i) (q i) := by
  induction l generalizing p q with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons o l ih =>
    obtain ⟨a,b,c⟩ := ih (oneP p o) (oneP q o)
    obtain ⟨x,y,z⟩ := oneP_stat p q o i
    exact ⟨a.trans x,b.trans y,c.trans z⟩

@[simp] theorem locals_wt (p : Pa) (l : List Local) : wt (localsP p l) = wt p :=
  total_eq fun i => (local_stat p p l i).1
@[simp] theorem locals_mass (p q : Pa) (l : List Local) :
    mass (localsP p l) (localsP q l) = mass p q :=
  total_eq fun i => (local_stat p q l i).2.1
@[simp] theorem locals_clash (p q : Pa) (l : List Local) :
    clash (localsP p l) (localsP q l) = clash p q :=
  total_eq fun i => (local_stat p q l i).2.2

def FlowOn (l : List Wire) (p q r s : Pa) :=
  Flow (over l (fun i => active (p i))) (over l (fun i => occupied (p i) (q i)))
    (over l (fun i => cross (p i) (q i))) (over l (fun i => active (r i)))
    (over l (fun i => occupied (r i) (s i))) (over l (fun i => cross (r i) (s i)))

theorem flow_pair {l : List Wire} {a b : Wire} {p q r s : Pa}
    (h : FlowOn l p q r s)
    (hr : r a = ctrl (p a) (p b)) (hs : s a = ctrl (q a) (q b))
    (ht : r b = targ (p a) (p b)) (hu : s b = targ (q a) (q b)) :
    FlowOn (a::b::l) p q r s := by
  unfold FlowOn
  simp only [over_cons, hr, hs, ht, hu, ← Nat.add_assoc]
  exact flow_add (flow_gate (p a) (p b) (q a) (q b)) h

theorem flow_perm {l k : List Wire} {p q r s : Pa} (e : l.Perm k) (h : FlowOn k p q r s) :
    FlowOn l p q r s := by
  unfold FlowOn
  simp only [over_perm e]
  exact h

theorem flow_change {l : List Wire} {p q r s x y : Pa}
    (a : ∀ i ∈ l, p i = x i) (b : ∀ i ∈ l, q i = y i)
    (h : FlowOn l x y r s) : FlowOn l p q r s := by
  unfold FlowOn
  rw [over_congr (f:=fun i => active (p i)) (g:=fun i => active (x i))
         (fun i hi => by rw [a i hi]),
      over_congr (f:=fun i => occupied (p i) (q i)) (g:=fun i => occupied (x i) (y i))
         (fun i hi => by rw [a i hi,b i hi]),
      over_congr (f:=fun i => cross (p i) (q i)) (g:=fun i => cross (x i) (y i))
         (fun i hi => by rw [a i hi,b i hi])]
  exact h

theorem gates_flow (g : List Pair) (hg : Good g) (l : List Wire) (nl : l.Nodup)
    (sub : ends g ⊆ l) (p q : Pa) : FlowOn l p q (gatesP p g) (gatesP q g) := by
  induction g generalizing l p q with
  | nil => exact flow_stay _ _ _
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ne,na,nb,gg⟩ := good_cons hg
    have al : a ∈ l := sub (by simp [ends])
    have bl : b ∈ l.erase a := (List.mem_erase_of_ne ne.symm).mpr (sub (by simp [ends]))
    let k := (l.erase a).erase b
    have sk : ends g ⊆ k := by
      intro i hi
      have ia : i ≠ a := by intro e; subst i; contradiction
      have ib : i ≠ b := by intro e; subst i; contradiction
      exact (List.mem_erase_of_ne ib).mpr ((List.mem_erase_of_ne ia).mpr
        (sub (by change i ∈ a::b::ends g; simp [hi])))
    have pk : l.Perm (a::b::k) := (List.perm_cons_erase al).trans (.cons _ (List.perm_cons_erase bl))
    have same (z : Pa) : ∀ i ∈ k, z i = cxP z (a,b) i := by
      intro i hi
      have ia : i ≠ a := by
        intro e; subst i
        exact nl.not_mem_erase (List.mem_of_mem_erase hi : a ∈ l.erase a)
      have ib : i ≠ b := by
        intro e; subst i
        exact (nl.erase a).not_mem_erase hi
      simp [cxP,ia,ib]
    apply flow_perm pk
    have rest := ih gg k ((nl.erase a).erase b) sk (cxP p (a,b)) (cxP q (a,b))
    apply flow_pair (flow_change (same p) (same q) rest)
    · rw [gatesP_out _ _ _ na]; simp [cxP]
    · rw [gatesP_out _ _ _ na]; simp [cxP]
    · rw [gatesP_out _ _ _ nb]; simp [cxP,Ne.symm ne]
    · rw [gatesP_out _ _ _ nb]; simp [cxP,Ne.symm ne]

theorem round_flow (l : Layer) (hl : l.valid) (p q : Pa) :
    Flow (wt p) (mass p q) (clash p q) (wt (roundP p l))
      (mass (roundP p l) (roundP q l)) (clash (roundP p l) (roundP q l)) := by
  simp only [roundP, locals_wt, locals_mass, locals_clash]
  exact gates_flow l.gates hl wires (List.nodup_finRange _) (fun {_} _ => List.mem_finRange _) p q

theorem idle_flow (l : Layer) (hl : l.valid) (b : Wire) (idle : b ∉ ends l.gates) (p q : Pa) :
    wt (roundP p l) + active (p b) ≤ 2 * wt p ∧
    mass (roundP p l) (roundP q l) + occupied (p b) (q b) ≤ 2 * mass p q ∧
    mass (roundP p l) (roundP q l) + clash (roundP p l) (roundP q l) + occupied (p b) (q b)
      ≤ 2 * mass p q + clash p q ∧
    mass (roundP p l) (roundP q l) + clash p q + occupied (p b) (q b)
      ≤ 2 * mass p q + clash (roundP p l) (roundP q l) := by
  have sub : ends l.gates ⊆ wires.erase b := by
    intro i hi
    have ne : i ≠ b := by intro e; subst i; contradiction
    exact (List.mem_erase_of_ne ne).mpr (List.mem_finRange _)
  have t := gates_flow l.gates hl _ ((List.nodup_finRange 23).erase b) sub p q
  unfold FlowOn Flow at t
  simp only [roundP,locals_wt,locals_mass,locals_clash]
  simp only [wt,mass,clash,total_erase b,gatesP_out _ _ b idle,wires]
  omega

end Golay
