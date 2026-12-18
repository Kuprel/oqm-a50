import Proof.Lemmas.Signs

/-! Direct verification of Pauli propagation for the unnormalised Gaussian
amplitudes in Core. We do not need an explicit phase register. Transport a
common linear map of the amplitudes, starting from the identity. -/
namespace Golay

def negA (v : Amp) : Amp := (-v.1,-v.2)
def signA (b : Bool) (v : Amp) : Amp := if b then negA v else v
def rotA (b : Bool) (v : Amp) : Amp := if b then mulI v else v
def combine (b : Bool) (a c : Amp) : Amp := if b then minus a c else plus a c

structure LinearA (f : Amp → Amp) : Prop where
  zero : f (0,0) = (0,0)
  add : ∀ a b, f (plus a b) = plus (f a) (f b)
  sub : ∀ a b, f (minus a b) = minus (f a) (f b)
  im : ∀ a, f (mulI a) = mulI (f a)

theorem linear_id : LinearA id := ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
theorem linear_comp {f g : Amp → Amp} (hf : LinearA f) (hg : LinearA g) :
    LinearA (fun x => f (g x)) := by
  constructor
  · rw [hg.zero,hf.zero]
  · intro a b; rw [hg.add,hf.add]
  · intro a b; rw [hg.sub,hf.sub]
  · intro a; rw [hg.im,hf.im]

theorem linear_sign (s : Bool) : LinearA (signA s) := by
  cases s
  · exact linear_id
  · constructor
    · rfl
    · intro a b; apply Prod.ext <;> simp [signA,negA,plus] <;> omega
    · intro a b; apply Prod.ext <;> simp [signA,negA,minus] <;> omega
    · intro a; rfl

theorem linear_rot (s : Bool) : LinearA (rotA s) := by
  cases s
  · exact linear_id
  · constructor
    · rfl
    · intro a b; apply Prod.ext <;> simp [rotA,mulI,plus] <;> omega
    · intro a b; apply Prod.ext <;> simp [rotA,mulI,minus] <;> omega
    · intro a; rfl

theorem lin_combine {f : Amp → Amp} (hf : LinearA f) (r : Bool) (a b : Amp) :
    f (combine r a b) = combine r (f a) (f b) := by
  cases r
  · exact hf.add _ _
  · exact hf.sub _ _

theorem lin_rotate {f : Amp → Amp} (hf : LinearA f) (r : Bool) (a : Amp) :
    f (rotA r a) = rotA r (f a) := by
  cases r
  · rfl
  · exact hf.im _

theorem s_rule (x r d : Bool) (a : Amp) :
    rotA (r ^^ x) (signA d a) = signA (d ^^ (x && r)) (rotA x (rotA r a)) := by
  cases x <;> cases r <;> cases d <;> simp [signA,rotA,negA,mulI]

theorem h_rule (x z r d : Bool) (a : Bool → Amp) :
    combine (r ^^ z)
      (signA ((z && (false ^^ x)) ^^ ((x && r) ^^ d)) (a (false ^^ x)))
      (signA ((z && (true ^^ x)) ^^ ((x && r) ^^ d)) (a (true ^^ x))) =
    signA d (signA (x && z) (combine r (a false) (a true))) := by
  cases x <;> cases z <;> cases r <;> cases d <;>
    apply Prod.ext <;> simp [combine,signA,negA,plus,minus] <;> omega

def Eigen (ψ : Wave) (p : Pa) : Prop :=
  ∃ f : Amp → Amp, LinearA f ∧ ∀ w, ψ (sh p w) = signA (dot (Zs p) w) (f (ψ w))

theorem eigen_initial (p : Pa) (h : ∀ i, (p i).1 = false) : Eigen initial p := by
  refine ⟨id,linear_id,?_⟩
  intro w
  have hw : sh p w = w := by funext i; simp [sh,h]
  rw [hw]
  by_cases e : w = emptyW
  · rw [e,dot_empty]; rfl
  · have bad : (List.finRange 23).all (fun i => !(w i)) ≠ true := by
      intro he
      apply e
      funext i
      have f := List.all_eq_true.mp he i (List.mem_finRange i)
      simpa [emptyW] using f
    unfold initial
    rw [if_neg bad]
    cases dot (Zs p) w <;> rfl

theorem eigen_H {ψ : Wave} {p : Pa} (h : Eigen ψ p) (j : Wire) :
    Eigen (applyLocal ψ (.h j)) (oneP p (.h j)) := by
  obtain ⟨f,hf,eq⟩ := h
  refine ⟨_,linear_comp (linear_sign ((p j).1 && (p j).2)) hf,?_⟩
  intro w
  change combine (sh (oneP p (.h j)) w j)
    (ψ (put (sh (oneP p (.h j)) w) j false))
    (ψ (put (sh (oneP p (.h j)) w) j true)) =
    signA (dot (Zs (oneP p (.h j))) w)
      (signA ((p j).1 && (p j).2) (f (combine (w j) (ψ (put w j false)) (ψ (put w j true)))))
  have val : sh (oneP p (.h j)) w j = (w j ^^ (p j).2) := by simp [sh,oneP,hAxis]
  rw [val,sh_H,sh_H,eq,eq,dot_H,dot_H,lin_combine hf]
  exact h_rule (p j).1 (p j).2 (w j) (dot (Zs (oneP p (.h j))) w)
    (fun v => f (ψ (put w j v)))

theorem eigen_S {ψ : Wave} {p : Pa} (h : Eigen ψ p) (j : Wire) :
    Eigen (applyLocal ψ (.s j)) (oneP p (.s j)) := by
  obtain ⟨f,hf,eq⟩ := h
  refine ⟨_,linear_comp (linear_rot (p j).1) hf,?_⟩
  intro w
  change rotA (sh (oneP p (.s j)) w j) (ψ (sh (oneP p (.s j)) w)) =
    signA (dot (Zs (oneP p (.s j))) w) (rotA (p j).1 (f (rotA (w j) (ψ w))))
  rw [sh_S,eq,dot_S,lin_rotate hf]
  exact s_rule (p j).1 (w j) (dot (Zs p) w) (f (ψ w))

theorem eigen_CX {ψ : Wave} {p : Pa} (h : Eigen ψ p) {a b : Wire} (ne : a ≠ b) :
    Eigen (applyCX ψ (a,b)) (cxP p (a,b)) := by
  obtain ⟨f,hf,eq⟩ := h
  refine ⟨f,hf,?_⟩
  intro w
  change ψ (flipCX (a,b) (sh (cxP p (a,b)) w)) =
    signA (dot (Zs (cxP p (a,b))) w) (f (ψ (flipCX (a,b) w)))
  rw [sh_CX p ne,eq,dot_CX]

theorem eigen_locals {ψ : Wave} {p : Pa} (h : Eigen ψ p) (l : List Local) :
    Eigen (l.foldl applyLocal ψ) (localsP p l) := by
  induction l generalizing ψ p with
  | nil => exact h
  | cons o l ih =>
    cases o with
    | h j => exact ih (eigen_H h j)
    | s j => exact ih (eigen_S h j)

theorem eigen_gates {ψ : Wave} {p : Pa} (h : Eigen ψ p) {g : List Pair} (v : Good g) :
    Eigen (g.foldl applyCX ψ) (gatesP p g) := by
  induction g generalizing ψ p with
  | nil => exact h
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ne,_,_,good⟩ := good_cons v
    exact ih (eigen_CX h ne) good

theorem eigen_round {ψ : Wave} {p : Pa} (h : Eigen ψ p) {l : Layer} (v : l.valid) :
    Eigen (applyLayer ψ l) (roundP p l) :=
  eigen_locals (eigen_gates h v) _

end Golay
