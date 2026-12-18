import Proof.Lemmas.Eigen

/-! A finite projective normal form for the free local H and S gates. -/

namespace Compact
open Golay

def Scales (ψ φ : Wave) : Prop :=
  ∃ f : Amp → Amp, LinearA f ∧ (∀ a b, f a = f b → a = b) ∧ ∀ w, ψ w = f (φ w)

theorem same (ψ : Wave) : Scales ψ ψ :=
  ⟨id, linear_id, fun _ _ h => h, fun _ => rfl⟩

theorem Scales.trans {ψ φ ρ : Wave} (h : Scales ψ φ) (k : Scales φ ρ) :
    Scales ψ ρ := by
  obtain ⟨f,lf,if',a⟩ := h
  obtain ⟨g,lg,ig,b⟩ := k
  exact ⟨_, linear_comp lf lg, fun _ _ he => ig _ _ (if' _ _ he),
    fun w => (a w).trans (congrArg f (b w))⟩

theorem scalar_local {f : Amp → Amp} (hf : LinearA f) (ψ φ : Wave)
    (h : ∀ w, ψ w = f (φ w)) (o : Local) (w : Bits) :
    applyLocal ψ o w = f (applyLocal φ o w) := by
  cases o with
  | h i => cases a : w i <;> simp [applyLocal,a,h,hf.add,hf.sub]
  | s i => cases a : w i <;> simp [applyLocal,a,h,hf.im]

theorem Scales.more {ψ φ : Wave} (h : Scales ψ φ) (l : List Local) :
    Scales (l.foldl applyLocal ψ) (l.foldl applyLocal φ) := by
  induction l generalizing ψ φ with
  | nil => exact h
  | cons o t ih =>
    obtain ⟨f,hf,inj,a⟩ := h
    exact ih (ψ:=applyLocal ψ o) (φ:=applyLocal φ o)
      ⟨f,hf,inj,scalar_local hf _ _ a o⟩

theorem Scales.gates {ψ φ : Wave} (h : Scales ψ φ) (l : List Pair) :
    Scales (l.foldl applyCX ψ) (l.foldl applyCX φ) := by
  induction l generalizing ψ φ with
  | nil => exact h
  | cons o t ih =>
    obtain ⟨f,hf,inj,a⟩ := h
    exact ih (ψ:=applyCX ψ o) (φ:=applyCX φ o) ⟨f,hf,inj,fun _ => a _⟩

theorem Scales.exact {ψ φ : Wave} (h : Scales ψ φ) (e : exactRay ψ) :
    exactRay φ := by
  obtain ⟨f,hf,inj,a⟩ := h
  obtain ⟨b,nb,hb⟩ := e
  have de : dual emptyW := by intro j; simp [parity,emptyW]
  have zero := (a emptyW).symm.trans ((hb _).1 de)
  refine ⟨φ emptyW,?_,fun w => ⟨fun hw => inj _ _ ?_,fun hw => inj _ _ ?_⟩⟩
  · intro k; rw [k,hf.zero] at zero; exact nb zero.symm
  · exact ((a w).symm.trans ((hb w).1 hw)).trans zero.symm
  · exact ((a w).symm.trans ((hb w).2 hw)).trans hf.zero.symm

abbrev Index := Fin 24
abbrev Factor := Fin 10
abbrev Column := Amp × Amp

def scale (i : Factor) (z : Amp) : Amp :=
  match i.val with
  | 0 => z
  | 1 => mulI z
  | 2 => negA z
  | 3 => negA (mulI z)
  | 4 => plus z z
  | 5 => mulI (plus z z)
  | 6 => negA (plus z z)
  | 7 => negA (mulI (plus z z))
  | 8 => plus z (mulI z)
  | _ => minus z (mulI z)

theorem scale_ok (i : Factor) :
    LinearA (scale i) ∧ (∀ a b, scale i a = scale i b → a = b) := by
  have all : ∀ k : Factor, k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨
      k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 := by decide
  constructor
  · constructor
    · rcases all i with e|e|e|e|e|e|e|e|e|e <;> simp [scale,e,negA,plus,minus,mulI]
    · intro a b; apply Prod.ext <;> rcases all i with e|e|e|e|e|e|e|e|e|e <;>
        simp [scale,e,plus,negA,mulI,minus] <;> omega
    · intro a b; apply Prod.ext <;> rcases all i with e|e|e|e|e|e|e|e|e|e <;>
        simp [scale,e,plus,negA,mulI,minus] <;> omega
    · intro a; apply Prod.ext <;> rcases all i with e|e|e|e|e|e|e|e|e|e <;>
        simp [scale,e,plus,negA,mulI,minus] <;> omega
  · intro a b h
    apply Prod.ext <;> rcases all i with e|e|e|e|e|e|e|e|e|e <;>
      simp [scale,e,plus,negA,mulI,minus,Prod.ext_iff] at h ⊢ <;> omega

-- true is H, false is S. Lists are written in execution order.
def step (v : Column) (b : Bool) : Column :=
  if b then (plus v.1 v.2,minus v.1 v.2) else (v.1,mulI v.2)

def run (l : List Bool) (v : Column) := l.foldl step v

def word (i : Index) : List Bool :=
  match i.val with
  | 0 => []
  | 1 => [true,false,false,true]
  | 2 => [true]
  | 3 => [true,false]
  | 4 => [true,false,false]
  | 5 => [true,false,false,false]
  | 6 => [false]
  | 7 => [false,true,false,false,true]
  | 8 => [false,true]
  | 9 => [false,true,false]
  | 10 => [false,true,false,false]
  | 11 => [false,true,false,false,false]
  | 12 => [false,false]
  | 13 => [false,false,true,false,false,true]
  | 14 => [false,false,true]
  | 15 => [false,false,true,false]
  | 16 => [false,false,true,false,false]
  | 17 => [false,false,true,false,false,false]
  | 18 => [false,false,false]
  | 19 => [false,false,false,true,false,false,true]
  | 20 => [false,false,false,true]
  | 21 => [false,false,false,true,false]
  | 22 => [false,false,false,true,false,false]
  | _ => [false,false,false,true,false,false,false]

def prepend (i : Index) (b : Bool) : Index × Factor :=
  match i.val with
  | 0 => if b then (2,0) else (6,0)
  | 1 => if b then (14,4) else (7,0)
  | 2 => if b then (0,4) else (8,0)
  | 3 => if b then (6,4) else (9,0)
  | 4 => if b then (12,4) else (10,0)
  | 5 => if b then (18,4) else (11,0)
  | 6 => if b then (3,0) else (12,0)
  | 7 => if b then (17,5) else (13,0)
  | 8 => if b then (23,8) else (14,0)
  | 9 => if b then (20,8) else (15,0)
  | 10 => if b then (21,8) else (16,0)
  | 11 => if b then (22,8) else (17,0)
  | 12 => if b then (4,0) else (18,0)
  | 13 => if b then (16,6) else (19,0)
  | 14 => if b then (1,0) else (20,0)
  | 15 => if b then (19,1) else (21,0)
  | 16 => if b then (13,2) else (22,0)
  | 17 => if b then (7,3) else (23,0)
  | 18 => if b then (5,0) else (0,0)
  | 19 => if b then (15,7) else (1,0)
  | 20 => if b then (9,9) else (2,0)
  | 21 => if b then (10,9) else (3,0)
  | 22 => if b then (11,9) else (4,0)
  | _ => if b then (8,9) else (5,0)

set_option maxHeartbeats 6000000 in
theorem transition (i : Index) (b : Bool) (x : Column) :
    run (b :: word i) x =
    let t := prepend i b
    let y := run (word t.1) x
    (scale t.2 y.1, scale t.2 y.2) := by
  have h : ∀ k : Index, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
  · change run [false] x = (let y := run [false] x; (y.1,y.2))
    simp [run,step,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true] x = (let y := run [true] x; (y.1,y.2))
    simp [run,step,plus,minus] <;> (repeat' apply And.intro) <;> omega
  · change run [false,true,false,false,true] x = (let y := run [false,true,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,true,false,false,true] x = (let y := run [false,false,true] x; (plus y.1 y.1,plus y.2 y.2))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,true] x = (let y := run [false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,true] x = (let y := run [] x; (plus y.1 y.1,plus y.2 y.2))
    simp [run,step,plus,minus,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,true,false] x = (let y := run [false,true,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,true,false] x = (let y := run [false] x; (plus y.1 y.1,plus y.2 y.2))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,true,false,false] x = (let y := run [false,true,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,true,false,false] x = (let y := run [false,false] x; (plus y.1 y.1,plus y.2 y.2))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,true,false,false,false] x = (let y := run [false,true,false,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,true,false,false,false] x = (let y := run [false,false,false] x; (plus y.1 y.1,plus y.2 y.2))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false] x = (let y := run [false,false] x; (y.1,y.2))
    simp [run,step,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false] x = (let y := run [true,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,true,false,false,true] x = (let y := run [false,false,true,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,true,false,false,true] x = (let y := run [false,false,true,false,false,false] x; (mulI (plus y.1 y.1),mulI (plus y.2 y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,true] x = (let y := run [false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,true] x = (let y := run [false,false,false,true,false,false,false] x; (plus y.1 (mulI y.1),plus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,true,false] x = (let y := run [false,false,true,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,true,false] x = (let y := run [false,false,false,true] x; (plus y.1 (mulI y.1),plus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,true,false,false] x = (let y := run [false,false,true,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,true,false,false] x = (let y := run [false,false,false,true,false] x; (plus y.1 (mulI y.1),plus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,true,false,false,false] x = (let y := run [false,false,true,false,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,true,false,false,false] x = (let y := run [false,false,false,true,false,false] x; (plus y.1 (mulI y.1),plus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false] x = (let y := run [false,false,false] x; (y.1,y.2))
    simp [run,step,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false] x = (let y := run [true,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,true,false,false,true] x = (let y := run [false,false,false,true,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,true,false,false,true] x = (let y := run [false,false,true,false,false] x; (negA (plus y.1 y.1),negA (plus y.2 y.2)))
    simp [run,step,plus,minus,mulI,negA,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,true] x = (let y := run [false,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,true] x = (let y := run [true,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,true,false] x = (let y := run [false,false,false,true,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,true,false] x = (let y := run [false,false,false,true,false,false,true] x; (mulI y.1,mulI y.2))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,true,false,false] x = (let y := run [false,false,false,true,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,true,false,false] x = (let y := run [false,false,true,false,false,true] x; (negA y.1,negA y.2))
    simp [run,step,plus,minus,mulI,negA,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,true,false,false,false] x = (let y := run [false,false,false,true,false,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,true,false,false,false] x = (let y := run [false,true,false,false,true] x; (negA (mulI y.1),negA (mulI y.2)))
    simp [run,step,plus,minus,mulI,negA,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false] x = (let y := run [] x; (y.1,y.2))
    simp [run,step,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false] x = (let y := run [true,false,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false,true,false,false,true] x = (let y := run [true,false,false,true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false,true,false,false,true] x = (let y := run [false,false,true,false] x; (negA (mulI (plus y.1 y.1)),negA (mulI (plus y.2 y.2))))
    simp [run,step,plus,minus,mulI,negA,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false,true] x = (let y := run [true] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false,true] x = (let y := run [false,true,false] x; (minus y.1 (mulI y.1),minus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false,true,false] x = (let y := run [true,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false,true,false] x = (let y := run [false,true,false,false] x; (minus y.1 (mulI y.1),minus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false,true,false,false] x = (let y := run [true,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false,true,false,false] x = (let y := run [false,true,false,false,false] x; (minus y.1 (mulI y.1),minus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega
  · change run [false,false,false,false,true,false,false,false] x = (let y := run [true,false,false,false] x; (y.1,y.2))
    simp [run,step,plus,minus,mulI] <;> (repeat' apply And.intro) <;> omega
  · change run [true,false,false,false,true,false,false,false] x = (let y := run [false,true] x; (minus y.1 (mulI y.1),minus y.2 (mulI y.2)))
    simp [run,step,plus,minus,mulI,Prod.ext_iff] <;> (repeat' apply And.intro) <;> omega

end Compact
