import Std

/- Logical zero in the cyclic coordinates of the binary Golay code.
   Amplitudes are unnormalised Gaussian integers. Omitting the common factor
   1/√2 on each H has no effect on equality of the output ray. -/
namespace Golay
abbrev Wire := Fin 23
abbrev Bits := Wire → Bool
abbrev Amp := Int × Int
abbrev Wave := Bits → Amp
def plus (u v : Amp) : Amp := (u.1 + v.1, u.2 + v.2)
def minus (u v : Amp) : Amp := (u.1 - v.1, u.2 - v.2)
def mulI (u : Amp) : Amp := (-u.2, u.1)
def put (w : Bits) (q : Wire) (b : Bool) : Bits := fun i => if i = q then b else w i
def initial : Wave := fun w =>
  if (List.finRange 23).all (fun i => !(w i)) then (1,0) else (0,0)

inductive Local where
  | h (q : Wire)
  | s (q : Wire)

def applyLocal (ψ : Wave) (op : Local) : Wave :=
  match op with
  | .h q => fun w =>
      let a := ψ (put w q false)
      let b := ψ (put w q true)
      if w q then minus a b else plus a b
  | .s q => fun w => if w q then mulI (ψ w) else ψ w

abbrev Pair := Wire × Wire
def applyCX (ψ : Wave) (p : Pair) : Wave := fun w =>
  ψ (put w p.2 (w p.1 ^^ w p.2))

structure Layer where
  gates : List Pair
  afterGates : List Local

def Layer.valid (l : Layer) : Prop :=
  (l.gates.flatMap (fun p => [p.1,p.2])).Nodup

def applyLayer (ψ : Wave) (l : Layer) : Wave :=
  l.afterGates.foldl applyLocal (l.gates.foldl applyCX ψ)

structure Circuit where
  before : List Local
  layers : List Layer

def output (c : Circuit) : Wave :=
  c.layers.foldl applyLayer (c.before.foldl applyLocal initial)

-- Test orthogonality to x^j g, j = 0,...,11. Wire i is the coefficient of x^i.
def parity (w : Bits) (j : Fin 12) : Bool :=
  ([0,2,4,5,6,10,11] : List Nat).foldl (fun a k =>
    a ^^ (if h : j.val + k < 23 then w ⟨j.val+k,h⟩ else false)) false
def dual (w : Bits) : Prop := ∀ j : Fin 12, parity w j = false

def exactRay (ψ : Wave) : Prop :=
  ∃ a : Amp, a ≠ (0,0) ∧ ∀ w : Bits,
    (dual w → ψ w = a) ∧ (¬ dual w → ψ w = (0,0))

def Can (d : Nat) : Prop :=
  ∃ c : Circuit, c.layers.length ≤ d ∧ (∀ l ∈ c.layers, l.valid) ∧ exactRay (output c)

def Opt (d : Nat) : Prop := Can d ∧ ∀ k : Nat, k < d → ¬ Can k
end Golay
