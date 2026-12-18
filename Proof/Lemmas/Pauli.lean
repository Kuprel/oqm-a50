import Proof.Core

/-! Unsigned tensor Pauli labels. The two bits, in order, are the X and Z exponents. -/
namespace Golay

abbrev Axis := Bool × Bool
abbrev Pa := Wire → Axis

instance axesDecidable (p : Axis → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ x y : Bool, p (x,y)) ⟨fun h a => h a.1 a.2, fun h x y => h (x,y)⟩

def off : Axis := (false, false)
def mix (a b : Axis) : Axis := (a.1 ^^ b.1, a.2 ^^ b.2)
def joinP (p q : Pa) : Pa := fun i => mix (p i) (q i)
def zAt (b : Wire) : Pa := fun i => (false, decide (i = b))
def Xs (p : Pa) : Bits := fun i => (p i).1
def Zs (p : Pa) : Bits := fun i => (p i).2

def hAxis (a : Axis) : Axis := (a.2, a.1)
def sAxis (a : Axis) : Axis := (a.1, a.1 ^^ a.2)
def ctrl (a b : Axis) : Axis := (a.1, a.2 ^^ b.2)
def targ (a b : Axis) : Axis := (a.1 ^^ b.1, b.2)

def oneP (p : Pa) (o : Local) : Pa :=
  match o with
  | .h j => fun i => if i = j then hAxis (p i) else p i
  | .s j => fun i => if i = j then sAxis (p i) else p i

def cxP (p : Pa) (e : Pair) : Pa := fun i =>
  if i = e.1 then ctrl (p e.1) (p e.2)
  else if i = e.2 then targ (p e.1) (p e.2)
  else p i

def localsP (p : Pa) (l : List Local) : Pa := l.foldl oneP p
def gatesP (p : Pa) (g : List Pair) : Pa := g.foldl cxP p
def roundP (p : Pa) (l : Layer) : Pa := localsP (gatesP p l.gates) l.afterGates

def ends (g : List Pair) := g.flatMap (fun e => [e.1,e.2])
def Good (g : List Pair) := (ends g).Nodup

theorem good_cons {a b : Wire} {g : List Pair} (h : Good ((a,b)::g)) :
    a ≠ b ∧ a ∉ ends g ∧ b ∉ ends g ∧ Good g := by
  simpa [Good, ends, List.nodup_cons, and_assoc] using h

theorem gatesP_out (p : Pa) (g : List Pair) (i : Wire) (h : i ∉ ends g) :
    gatesP p g i = p i := by
  induction g generalizing p with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    have h' : i ≠ a ∧ i ≠ b ∧ i ∉ ends g := by
      simpa [ends, and_assoc] using h
    change gatesP (cxP p (a,b)) g i = p i
    rw [ih _ h'.2.2]
    simp [cxP,h'.1,h'.2.1]

theorem oneP_join (p q : Pa) (o : Local) :
    oneP (joinP p q) o = joinP (oneP p o) (oneP q o) := by
  funext i
  cases o with
  | h j => by_cases e : i = j <;> simp [oneP,joinP,hAxis,mix,e]
  | s j =>
    have s : ∀ a b : Axis, sAxis (mix a b) = mix (sAxis a) (sAxis b) := by decide
    by_cases e : i = j <;> simp [oneP,joinP,e,s]

theorem cxP_join (p q : Pa) (e : Pair) :
    cxP (joinP p q) e = joinP (cxP p e) (cxP q e) := by
  have inter : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  funext i
  simp only [cxP,joinP]
  split
  · exact Prod.ext rfl (inter _ _ _ _)
  · split
    · exact Prod.ext (inter _ _ _ _) rfl
    · rfl

theorem localsP_join (p q : Pa) (l : List Local) :
    localsP (joinP p q) l = joinP (localsP p l) (localsP q l) := by
  induction l generalizing p q with
  | nil => rfl
  | cons o l ih => simp only [localsP,List.foldl_cons,oneP_join]; exact ih _ _

theorem gatesP_join (p q : Pa) (g : List Pair) :
    gatesP (joinP p q) g = joinP (gatesP p g) (gatesP q g) := by
  induction g generalizing p q with
  | nil => rfl
  | cons e g ih => simp only [gatesP,List.foldl_cons,cxP_join]; exact ih _ _

theorem roundP_join (p q : Pa) (l : Layer) :
    roundP (joinP p q) l = joinP (roundP p l) (roundP q l) := by
  simp only [roundP,gatesP_join,localsP_join]

/-- The two input labels, their sum and all their permutations describe one plane. -/
theorem joinP_cancel (p q : Pa) : joinP p (joinP p q) = q := by
  funext i
  simp [joinP, mix]
theorem joinP_cancel' (p q : Pa) : joinP q (joinP p q) = p := by
  funext i
  simp [joinP,mix,Bool.xor_left_comm]

end Golay
