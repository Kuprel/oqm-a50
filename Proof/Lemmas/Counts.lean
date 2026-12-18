import Proof.Lemmas.Pauli

/-! A pair of Pauli constraints can be counted without choosing a basis for the
whole stabilizer. At each wire its image has binary rank zero, one, or two. -/
namespace Golay
def wires : List Wire := List.finRange 23
def over (l : List Wire) (f : Wire → Nat) : Nat := (l.map f).sum
def total (f : Wire → Nat) : Nat := over wires f

@[simp] theorem over_nil (f : Wire → Nat) : over [] f = 0 := rfl
@[simp] theorem over_cons (i : Wire) (l : List Wire) (f : Wire → Nat) :
    over (i::l) f = f i + over l f := by simp [over]

theorem over_perm {l k : List Wire} (h : l.Perm k) (f : Wire → Nat) : over l f = over k f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [over_cons, ih]
  | swap a b l => simp only [over_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem over_congr {l : List Wire} {f g : Wire → Nat} (h : ∀ i ∈ l, f i = g i) :
    over l f = over l g := by rw [over,over,List.map_eq_map_iff.mpr h]

theorem over_add (l : List Wire) (f g : Wire → Nat) :
    over l (fun i => f i + g i) = over l f + over l g := by
  induction l <;> simp_all only [over_nil,over_cons] <;> omega

theorem over_zero (l : List Wire) (f : Wire → Nat) (h : ∀ i ∈ l, f i = 0) : over l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [over_cons,h.1,ih h.2,Nat.add_zero]

theorem total_erase (b : Wire) (f : Wire → Nat) :
    total f = f b + over (wires.erase b) f :=
  (over_perm (List.perm_cons_erase (List.mem_finRange b)) f).trans (over_cons _ _ _)

theorem total_pair (a b : Wire) (hne : a ≠ b) (f : Wire → Nat)
    (h : ∀ i, i ≠ a → i ≠ b → f i = 0) : total f = f a + f b := by
  rw [total_erase a]
  have hb : b ∈ wires.erase a := (List.mem_erase_of_ne hne.symm).mpr (List.mem_finRange b)
  rw [over_perm (List.perm_cons_erase hb), over_cons]
  have nd : wires.Nodup := List.nodup_finRange _
  have hz : over ((wires.erase a).erase b) f = 0 := by
    apply over_zero
    intro i hi
    exact h i (by intro e; subst i; exact nd.not_mem_erase (List.mem_of_mem_erase hi : a ∈ wires.erase a))
      (by intro e; subst i; exact (nd.erase a).not_mem_erase (hi : b ∈ (wires.erase a).erase b))
  rw [hz, Nat.add_zero]

theorem total_single (a : Wire) (f : Wire → Nat) (h : ∀ i, i ≠ a → f i = 0) :
    total f = f a := by
  rw [total_erase a]
  have hz : over (wires.erase a) f = 0 := by
    apply over_zero
    intro i hi
    exact h i (fun e => (List.nodup_finRange 23).not_mem_erase (e ▸ hi : a ∈ wires.erase a))
  rw [hz, Nat.add_zero]

theorem total_add (f g : Wire → Nat) : total (fun i => f i + g i) = total f + total g :=
  over_add _ _ _

theorem total_eq {f g : Wire → Nat} (h : ∀ i, f i = g i) : total f = total g :=
  congrArg total (funext h)
theorem total_le {f g : Wire → Nat} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  unfold total
  generalize wires = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [over_cons,over_cons]
    exact Nat.add_le_add (h i) ih
theorem total_zero (f : Wire → Nat) (h : ∀ i, f i = 0) : total f = 0 :=
  over_zero _ f (fun i _ => h i)

def active (a : Axis) : Nat := (a.1 || a.2).toNat
def occupied (a b : Axis) : Nat := (a.1 || a.2 || b.1 || b.2).toNat
def cross (a b : Axis) : Nat := ((a.1 && b.2) ^^ (a.2 && b.1)).toNat
def wt (p : Pa) := total fun i => active (p i)
def mass (p q : Pa) := total fun i => occupied (p i) (q i)
def clash (p q : Pa) := total fun i => cross (p i) (q i)
def bw (v : Bits) := total fun i => (v i).toNat

theorem weight_triple (p q : Pa) :
    wt p + wt q + wt (joinP p q) = 2 * mass p q + clash p q := by
  have h : ∀ a b : Axis, active a + active b + active (mix a b) =
      occupied a b + occupied a b + cross a b := by decide
  unfold wt mass clash
  rw [Nat.two_mul, ← total_add, ← total_add, ← total_add, ← total_add]
  exact total_eq (fun i => h (p i) (q i))

theorem weight_bits (p : Pa) : bw (Xs p) + bw (Zs p) +
    bw (fun i => Xs p i ^^ Zs p i) = 2 * wt p := by
  have h : ∀ a : Axis, a.1.toNat + a.2.toNat + (a.1 ^^ a.2).toNat = active a + active a := by
    decide
  unfold wt bw
  rw [Nat.two_mul, ← total_add, ← total_add, ← total_add]
  exact total_eq (fun i => h (p i))

theorem mass_pr (p q : Pa) : mass p (joinP p q) = mass p q := by
  have h : ∀ a b : Axis, occupied a (mix a b) = occupied a b := by decide
  exact total_eq (fun i => h (p i) (q i))
theorem mass_qr (p q : Pa) : mass q (joinP p q) = mass p q := by
  have h : ∀ a b : Axis, occupied b (mix a b) = occupied a b := by decide
  exact total_eq (fun i => h (p i) (q i))
theorem clash_pr (p q : Pa) : clash p (joinP p q) = clash p q := by
  have h : ∀ a b : Axis, cross a (mix a b) = cross a b := by decide
  exact total_eq (fun i => h (p i) (q i))
theorem clash_qr (p q : Pa) : clash q (joinP p q) = clash p q := by
  have h : ∀ a b : Axis, cross b (mix a b) = cross a b := by decide
  exact total_eq (fun i => h (p i) (q i))

theorem zAt_wt (a : Wire) : wt (zAt a) = 1 := by
  unfold wt
  rw [total_single a _ (by intro i hi; simp [zAt,active,hi])]
  simp [zAt,active]

theorem zAt_pair (a b : Wire) (ne : a ≠ b) :
    wt (joinP (zAt a) (zAt b)) = 2 ∧ clash (zAt a) (zAt b) = 0 := by
  constructor
  · unfold wt
    rw [total_pair a b ne _ (by intro i ha hb; simp [joinP,mix,zAt,active,ha,hb])]
    simp [joinP,mix,zAt,active,ne,Ne.symm ne]
  · exact total_zero _ (by intro i; simp [cross,zAt])
end Golay
