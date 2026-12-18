import Proof.Lemmas.Linear

/-! Exact, positive amplitudes for Hadamards on distinct wires followed by
an arbitrary list of controlled additions. The inverse acts on masks. -/
namespace Golay

def FreeOn (s : List Wire) (w : Bits) : Prop := ∀ i, i ∉ s → w i = false
def Cube (s : List Wire) (ψ : Wave) : Prop := ∀ w,
  (FreeOn s w → ψ w = (1,0)) ∧ (¬ FreeOn s w → ψ w = (0,0))

theorem initial_cube : Cube [] initial := by
  intro w
  have all : (List.finRange 23).all (fun i => !(w i)) = true ↔ FreeOn [] w := by
    simp [List.all_eq_true,FreeOn,List.mem_finRange]
  unfold initial
  rw [← all]
  split <;> simp_all

theorem cube_H {ψ : Wave} {s : List Wire} (h : Cube s ψ) {q : Wire} (n : q ∉ s) :
    Cube (q::s) (applyLocal ψ (.h q)) := by
  intro w
  have hi : ¬ FreeOn s (put w q true) := by
    intro f
    have z := f q n
    simp [put] at z
  have lo : FreeOn (q::s) w ↔ FreeOn s (put w q false) := by
    constructor
    · intro k i ni
      by_cases e : i = q
      · simp [put,e]
      · simp [put,e,k i (by simp [e,ni])]
    · intro k i ni
      have neq : i ≠ q := by intro e; subst i; simp at ni
      have ns : i ∉ s := fun e => ni (List.mem_cons_of_mem q e)
      simpa [put,neq] using k i ns
  have f := (h _).2 hi
  constructor
  · intro good
    have t := (h _).1 (lo.mp good)
    simp [applyLocal,f,t,minus,plus]
  · intro bad
    have t := (h _).2 (mt lo.mpr bad)
    simp [applyLocal,f,t,minus,plus]

theorem grow_cube (a s : List Wire) (ψ : Wave) (ha : a.Nodup) (c : Cube s ψ)
    (fresh : ∀ i ∈ a, i ∉ s) :
    Cube (a ++ s) ((a.map Local.h).foldl applyLocal ψ) := by
  induction a generalizing s ψ with
  | nil => exact c
  | cons i a ih =>
    have nd := List.nodup_cons.mp ha
    have dis : ∀ j ∈ a, j ∉ i::s := by
      intro j hj
      have n : j ≠ i := by intro e; subst j; exact nd.1 hj
      simp [n,fresh _ (List.mem_cons_of_mem _ hj)]
    have k := ih (i::s) _ nd.2 (cube_H c (fresh i List.mem_cons_self)) dis
    have eq (w : Bits) : FreeOn ((i::a) ++ s) w ↔ FreeOn (a ++ i::s) w := by
      simp only [FreeOn,List.mem_append,List.mem_cons,or_assoc]
      simp only [show ∀ j : Wire, (j = i ∨ j ∈ a ∨ j ∈ s) ↔ (j ∈ a ∨ j = i ∨ j ∈ s) from
         fun _ => or_left_comm]
    intro w
    rw [eq]
    exact k w

def form (w : Bits) (u : Nat) : Bool := dot w (bitsOf u)

@[simp] theorem form_zero (w : Bits) : form w 0 = false := by
  have h : bitsOf 0 = emptyW := by funext i; exact Nat.zero_testBit _
  rw [form,h,dot_empty]

theorem form_xor (w : Bits) (a b : Nat) : form w (a ^^^ b) = (form w a ^^ form w b) := by
  have h : bitsOf (a ^^^ b) = bx (bitsOf a) (bitsOf b) := by
    funext i; exact Nat.testBit_xor _ _ _
  rw [form,h,dot_second]; rfl

theorem form_unit (w : Bits) (i : Wire) : form w (2^i.val) = w i := by
  unfold form
  rw [dot_omit _ _ i]
  have h : xorOn (wires.erase i) (fun j => w j && bitsOf (2^i.val) j) = false := by
    rw [← xorOn_false (wires.erase i)]
    apply xorOn_congr
    intro j hj
    have ne : i.val ≠ j.val := by
      intro e
      have k : i = j := Fin.ext e
      subst j
      exact (List.nodup_finRange 23).not_mem_erase hj
    simp [bitsOf,ne]
  rw [h]; simp [bitsOf]

def maskStep (p : Pair) (u : Wire → Nat) : Wire → Nat :=
  fun i => if i = p.2 then u p.1 ^^^ u p.2 else u i

def masks (g : List Pair) := g.foldr maskStep (fun i => 2^i.val)
def inverseAt (g : List Pair) (w : Bits) : Bits := fun i => form w (masks g i)

theorem mask_apply (ψ : Wave) (g : List Pair) (w : Bits) :
    g.foldl applyCX ψ w = ψ (inverseAt g w) := by
  induction g generalizing ψ with
  | nil =>
    have z : inverseAt [] w = w := by funext i; exact form_unit w i
    rw [z]; rfl
  | cons e g ih =>
    rw [List.foldl_cons,ih]
    unfold applyCX
    apply congrArg ψ
    funext i
    by_cases eq : i = e.2
    · subst i; simp [put,inverseAt,masks,maskStep,form_xor]
    · simp [put,inverseAt,masks,maskStep,eq]

theorem flat_CX (ψ : Wave) (g : List (List Pair)) :
    (g.map (fun t => Layer.mk t [])).foldl applyLayer ψ = g.flatten.foldl applyCX ψ := by
  induction g generalizing ψ with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.foldl_cons,List.flatten_cons,List.foldl_append]
    exact ih _

def hcx (s : List Wire) (g : List (List Pair)) : Circuit :=
  ⟨s.map Local.h,g.map (fun t => Layer.mk t [])⟩

theorem hcx_ray (s : List Wire) (g : List (List Pair)) (nd : s.Nodup)
    (matchCode : ∀ w, FreeOn s (inverseAt g.flatten w) ↔ dual w) : exactRay (output (hcx s g)) := by
  have c := grow_cube s [] initial nd initial_cube (by simp)
  rw [List.append_nil] at c
  refine ⟨(1,0),by decide,?_⟩
  intro w
  change (dual w → (g.map (fun t => Layer.mk t [])).foldl applyLayer
      ((s.map Local.h).foldl applyLocal initial) w = (1,0)) ∧
    (¬dual w → (g.map (fun t => Layer.mk t [])).foldl applyLayer
      ((s.map Local.h).foldl applyLocal initial) w = (0,0))
  rw [flat_CX,mask_apply,← matchCode]
  exact c _
end Golay
