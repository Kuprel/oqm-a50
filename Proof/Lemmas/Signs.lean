import Proof.Lemmas.Pauli
import Proof.Lemmas.Counts

/-! Character of a Z mask and the action of the X mask on indices. -/
namespace Golay

def xorOn (l : List Wire) (f : Wire → Bool) : Bool :=
  l.foldr (fun i b => f i ^^ b) false
def dot (v w : Bits) : Bool := xorOn wires fun i => v i && w i
def sh (p : Pa) (w : Bits) : Bits := fun i => w i ^^ (p i).1
def flipCX (e : Pair) (w : Bits) : Bits := put w e.2 (w e.1 ^^ w e.2)
def emptyW : Bits := fun _ => false

@[simp] theorem xorOn_nil (f : Wire → Bool) : xorOn [] f = false := rfl
@[simp] theorem xorOn_cons (i : Wire) (l : List Wire) (f : Wire → Bool) :
    xorOn (i::l) f = (f i ^^ xorOn l f) := rfl

theorem xorOn_perm {l k : List Wire} (h : l.Perm k) (f : Wire → Bool) : xorOn l f = xorOn k f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [xorOn_cons, ih]
  | swap a b l => simp only [xorOn_cons]; exact Bool.xor_left_comm _ _ _
  | trans _ _ ih ik => exact ih.trans ik

theorem xorOn_congr {l : List Wire} {f g : Wire → Bool} (h : ∀ i ∈ l, f i = g i) :
    xorOn l f = xorOn l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [xorOn_cons, xorOn_cons, h a List.mem_cons_self, ih (fun i hi => h i (by simp [hi]))]

theorem xorOn_false (l : List Wire) : xorOn l (fun _ => false) = false := by
  induction l <;> simp_all

@[simp] theorem dot_empty (v : Bits) : dot v emptyW = false := by
  simp [dot,emptyW,xorOn_false]

theorem dot_add (v w x : Bits) : dot (fun i => v i ^^ w i) x = (dot v x ^^ dot w x) := by
  unfold dot
  generalize wires = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have eq : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    rw [xorOn_cons,xorOn_cons,xorOn_cons,ih,Bool.and_xor_distrib_right,eq]

theorem dot_omit (v w : Bits) (q : Wire) :
    dot v w = ((v q && w q) ^^ xorOn (wires.erase q) (fun i => v i && w i)) :=
  xorOn_perm (List.perm_cons_erase (List.mem_finRange q)) _

theorem dot_at {v w x y : Bits} (q : Wire) (h : ∀ i, i ≠ q → (v i && w i) = (x i && y i)) :
    dot v w = ((v q && w q) ^^ ((x q && y q) ^^ dot x y)) := by
  rw [dot_omit v w q,dot_omit x y q]
  have rest : xorOn (wires.erase q) (fun i => v i && w i) =
      xorOn (wires.erase q) (fun i => x i && y i) := by
    apply xorOn_congr
    intro i hi
    apply h i
    intro e; subst i
    exact (List.nodup_finRange 23).not_mem_erase hi
  rw [rest]
  simp

theorem dot_CX (p : Pa) (a b : Wire) (w : Bits) :
    dot (Zs (cxP p (a,b))) w = dot (Zs p) (flipCX (a,b) w) := by
  have h₁ : dot (Zs (cxP p (a,b))) w =
      ((((p a).2 ^^ (p b).2) && w a) ^^ (((p a).2 && w a) ^^ dot (Zs p) w)) := by
    refine (dot_at a (x:=Zs p) (y:=w) ?_).trans ?_
    · intro i hi
      simp only [Zs,cxP,hi,ite_false]
      split
      · next e => subst i; rfl
      · rfl
    · simp [Zs,cxP,ctrl]
  have h₂ : dot (Zs p) (flipCX (a,b) w) =
      (((p b).2 && (w a ^^ w b)) ^^ (((p b).2 && w b) ^^ dot (Zs p) w)) := by
    refine (dot_at b (x:=Zs p) (y:=w) (fun i hi => ?_)).trans ?_
    · simp [flipCX,put,hi]
    · simp [Zs,flipCX,put]
  have logic : ∀ s t u v z : Bool, (((s ^^ t) && u) ^^ ((s && u) ^^ z)) =
      ((t && (u ^^ v)) ^^ ((t && v) ^^ z)) := by decide
  rw [h₁,h₂,logic (p a).2 (p b).2 (w a) (w b)]

theorem sh_CX (p : Pa) {a b : Wire} (hne : a ≠ b) (w : Bits) :
    flipCX (a,b) (sh (cxP p (a,b)) w) = sh p (flipCX (a,b) w) := by
  funext i
  by_cases ib : i = b
  · subst i
    have eq : ∀ x y z t : Bool, ((x ^^ z) ^^ (y ^^ (z ^^ t))) = ((x ^^ y) ^^ t) := by decide
    simp only [flipCX,sh,cxP,put,ite_true,Ne.symm hne,ite_false,ctrl,targ]
    exact eq _ _ _ _
  · by_cases ia : i = a
    · subst i
      simp [flipCX,sh,cxP,put,hne,ctrl]
    · simp [flipCX,sh,cxP,put,ia,ib]

theorem dot_S (p : Pa) (j : Wire) (w : Bits) :
    dot (Zs (oneP p (.s j))) w = (dot (Zs p) w ^^ ((p j).1 && w j)) := by
  refine (dot_at j (x:=Zs p) (y:=w) (fun i hi => ?_)).trans ?_
  · simp [Zs,oneP,hi]
  · have eq : ∀ x z b t : Bool, (((x ^^ z) && b) ^^ ((z && b) ^^ t)) = (t ^^ (x && b)) := by
      decide
    simp only [Zs,oneP,ite_true,sAxis]
    exact eq _ _ _ _

theorem sh_S (p : Pa) (j : Wire) (w : Bits) : sh (oneP p (.s j)) w = sh p w := by
  funext i
  by_cases h : i = j <;> simp [sh,oneP,h,sAxis]

theorem dot_H (p : Pa) (j : Wire) (w : Bits) (b : Bool) :
    dot (Zs p) (put w j b) =
      (((p j).2 && b) ^^ (((p j).1 && w j) ^^ dot (Zs (oneP p (.h j))) w)) := by
  refine (dot_at j (x:=Zs (oneP p (.h j))) (y:=w) (fun i hi => ?_)).trans ?_
  · simp [Zs,oneP,hi,put]
  · simp [Zs,oneP,put,hAxis]

theorem sh_H (p : Pa) (j : Wire) (w : Bits) (b : Bool) :
    put (sh (oneP p (.h j)) w) j b = sh p (put w j (b ^^ (p j).1)) := by
  funext i
  by_cases h : i = j <;> simp [sh,oneP,h,put]
end Golay
