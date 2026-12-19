import Bound.Paths

/-! An integer charge on directed edge ends. Reversing an end exchanges its
incoming and outgoing transfers. Only the constant and load terms survive. -/
namespace Bound
set_option synthInstance.maxSize 4096

/-- Transfer across an edge of weight w, from load d to load f.
The flags record whether either endpoint has a different port of gain ≥ 2. -/
def transfer (w d f : Nat) (h k : Bool) : Nat :=
  if w = 0 then
    if d = 3 then 8
    else if d = 2 ∧ f ≤ 1 then
      if h then (if f = 1 ∧ k then 4 else 5) else 3
    else 0
  else if w = 1 then
    if d = 3 then 4
    else if d = 2 ∧ f ≤ 2 then h.toNat
    else if d = 1 ∧ f = 2 then (!k).toNat
    else 0
  else 0

def other (a b : Nat) : Bool := decide (2 ≤ a ∨ 2 ≤ b)

def permitted (d u v a b z : Nat) (i j k : Bool) : Prop :=
  (d = 1 → a = 2 → b = 2 → z = 2 → i = false) ∧
  (d = 2 → a = 2 → b = 1 → z = 1 → u < 2 → v < 2 → j = true → k = false)

instance (d u v a b z : Nat) (i j k : Bool) :
    Decidable (permitted d u v a b z i j k) := by unfold permitted; infer_instance

def allowance (p q r a b z : Nat) (i j k : Bool) : Prop :=
  let d := p+q+r
  11*d + transfer p (a+p) d i (other b z) + transfer q (b+q) d j (other z a) +
    transfer r (z+r) d k (other a b) ≤
  21 + transfer p d (a+p) (other b z) i + transfer q d (b+q) (other z a) j +
    transfer r d (z+r) (other a b) k

instance (p q r a b z : Nat) (i j k : Bool) :
    Decidable (allowance p q r a b z i j k) := by unfold allowance; infer_instance

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem table :
    ∀ p' q' r' : Fin 3, ∀ a' b' z' : Fin 4,
    let p := p'.val
    let q := q'.val
    let r := r'.val
    let a := a'.val
    let b := b'.val
    let z := z'.val
    let d := p+q+r
    d ≤ 3 → a+p ≤ 3 → b+q ≤ 3 → z+r ≤ 3 →
    d+a ≤ 4 → d+b ≤ 4 → d+z ≤ 4 →
    d+a+b ≤ 5 → d+b+z ≤ 5 → d+z+a ≤ 5 →
    ∀ i j k : Bool,
    permitted d q r a b z i j k → permitted d r p b z a j k i →
    permitted d p q z a b k i j → allowance p q r a b z i j k := by
  decide +kernel

noncomputable def flag (g : Net) (x : V) (p : Port) : Bool := by
  classical
  exact decide (High g x p)

variable {g : Net} {x : V} {a b z : Port}

theorem flag_iff : flag g x a = true ↔ High g x a := by
  classical
  simp [flag]

theorem back_flag (h : (ports g x).Perm [a,b,z]) :
    flag g a.1 (x,a.2) = other (gain g b) (gain g z) := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,other,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,perm,hi⟩
    have e : [a,b,z].Perm [a,u,v] := h.symm.trans perm
    have mem := e.cons_inv.mem_iff.mpr (show u ∈ [u,v] by simp)
    simp at mem
    rcases mem with rfl|rfl <;> simp [hi]
  · rintro (p|p)
    · exact ⟨b,z,h,p⟩
    · exact ⟨z,b,swapLast h,p⟩

theorem allowed (c : Core g) (r : Rigid g []) (h : (ports g x).Perm [a,b,z]) :
    permitted (load g x) b.2 z.2 (gain g a) (gain g b) (gain g z)
      (flag g x a) (flag g x b) (flag g x z) := by
  constructor
  · intro d ag bg zg
    exact Bool.eq_false_iff.mpr (fun ha => limit_one c r h d ag bg zg (flag_iff.mp ha))
  · intro d ag bg zg low lowz hb
    exact Bool.eq_false_iff.mpr (fun hz =>
      limit_two c r h d ag bg zg low lowz (flag_iff.mp hb) (flag_iff.mp hz))

theorem facts (c : Core g) (p : a ∈ ports g x) :
    a.2 < 3 ∧ gain g a < 4 ∧ gain g a + a.2 = load g a.1 ∧ gain g a + a.2 ≤ 3 := by
  obtain ⟨_,e,he,r⟩ := port_ends p
  have := c.maxW e he
  have := single_le c a.1
  have := port_load_le p
  unfold gain
  omega

theorem local_table (c : Core g) (r : Rigid g []) (h : (ports g x).Perm [a,b,z]) :
    allowance a.2 b.2 z.2 (gain g a) (gain g b) (gain g z)
      (flag g x a) (flag g x b) (flag g x z) := by
  obtain ⟨ua,va,_,fa⟩ := facts c (h.mem_iff.mpr (by simp : a ∈ [a,b,z]))
  obtain ⟨ub,vb,_,fb⟩ := facts c (h.mem_iff.mpr (by simp : b ∈ [a,b,z]))
  obtain ⟨uz,vz,_,fz⟩ := facts c (h.mem_iff.mpr (by simp : z ∈ [a,b,z]))
  have t := table ⟨_,ua⟩ ⟨_,ub⟩ ⟨_,uz⟩ ⟨_,va⟩ ⟨_,vb⟩ ⟨_,vz⟩
  dsimp only at t
  rw [← weights h] at t
  have k := rotate h
  have l := rotate k
  exact t (single_le c x) fa fb fz (two c h) (two c k) (two c l)
    (three c h) (three c k) (three c l) _ _ _ (allowed c r h) (allowed c r k) (allowed c r l)

noncomputable def receive (g : Net) (x : V) (p : Port) :=
  11*p.2 + transfer p.2 (load g p.1) (load g x) (flag g x p) (flag g p.1 (x,p.2))
noncomputable def give (g : Net) (x : V) (p : Port) :=
  7 + transfer p.2 (load g x) (load g p.1) (flag g p.1 (x,p.2)) (flag g x p)

theorem local_charge (c : Core g) (r : Rigid g []) (x : V) :
    sum (ports g x) (receive g x) ≤ sum (ports g x) (give g x) := by
  have len := port_deg g x
  rcases c.cubic x with e|e
  · rw [List.eq_nil_of_length_eq_zero (len.trans e)]; exact Nat.le_refl _
  have trip : ∃ a b z, ports g x = [a,b,z] := by
    rw [e] at len
    generalize ports g x = l at *
    cases l with
    | nil => simp at len
    | cons a l =>
      cases l with
      | nil => simp at len
      | cons b l =>
        cases l with
        | nil => simp at len
        | cons z l =>
          rw [List.eq_nil_of_length_eq_zero (l:=l) (by simp only [List.length_cons] at len; omega)]
          exact ⟨a,b,z,rfl⟩
  obtain ⟨a,b,z,s⟩ := trip
  have h : (ports g x).Perm [a,b,z] := by rw [s]
  have t := local_table c r h
  unfold allowance at t
  dsimp only at t
  rw [← weights h, (facts c (h.mem_iff.mpr (by simp : a ∈ [a,b,z]))).2.2.1,
    (facts c (h.mem_iff.mpr (by simp : b ∈ [a,b,z]))).2.2.1,
    (facts c (h.mem_iff.mpr (by simp : z ∈ [a,b,z]))).2.2.1] at t
  simp only [s,sum_cons,sum_nil,receive,give,back_flag h,back_flag (rotate h),
    back_flag (rotate (rotate h))]
  have := weights h
  omega

theorem sharp_density (c : Core g) (r : Rigid g []) : 11 * mass g ≤ 7 * g.length := by
  obtain ⟨l,nd,h⟩ := vertices g
  have d := sum_le (l:=l) (fun x _ => local_charge c r x)
  rw [exchange l g (receive g) nd h,exchange l g (give g) nd h] at d
  have eq (t : Net) :
      sum t (fun e => receive g e.u (e.v,e.w) + receive g e.v (e.u,e.w)) + 14*t.length =
      sum t (fun e => give g e.u (e.v,e.w) + give g e.v (e.u,e.w)) + 22*mass t := by
    induction t with
    | nil => rfl
    | cons e t ih =>
      simp only [sum_cons,List.length_cons,mass_cons,receive,give] at ih ⊢
      omega
  have := eq g
  omega

theorem squeeze_rigid {x y a b : V} {L : List V} {s t : Nat}
    (c : Frame (branch x y a b s t g) (x::L))
    (r : Rigid (branch x y a b s t g) (x::L)) :
    Rigid (⟨a,b,1+s+t⟩::g) L := by
  have hx : x ∈ x::L := by simp
  obtain ⟨ny,dy⟩ := frame_end c hx
  have na := cannot_share s c hx
  have nb := cannot_share t ((samePerm ((List.Perm.swap _ _ _).cons _)).move c) hx
  have xy : x ≠ y := by intro h; subst y; contradiction
  have xa : x ≠ a := by intro h; subst a; contradiction
  have xb : x ≠ b := by intro h; subst b; contradiction
  have dx := (c.terminal _ hx).1
  simp only [branch,deg_cons,hit_self] at dx dy
  have ya : y ≠ a := by intro eq; subst a; simp only [hit_self] at dy; omega
  have yb : y ≠ b := by intro eq; subst b; simp only [hit_self] at dy; omega
  exact liftRigid r xa xb ya yb (by omega) (by omega) (List.nodup_cons.mp c.nd).1
    (fun h => ny (List.mem_cons_of_mem _ h))

theorem sharp_compress {L : List V} (c : Frame g L) (r : Rigid g L) :
    11 * (mass g + L.length) + 14*L.length ≤ 7*g.length := by
  induction L generalizing g with
  | nil =>
    have e : Core g := ⟨c.legal,fun x => c.rest x (by simp),c.safe⟩
    simpa using sharp_density e r
  | cons x L ih =>
    obtain ⟨y,a,b,s,t,u,h⟩ := shape c
    have k := ih (squeeze (h.move c)) (squeeze_rigid (h.move c) (sameRigid h r))
    rw [h.wt,h.size]
    simp only [branch,mass_cons,List.length_cons] at k ⊢
    omega

end Bound
