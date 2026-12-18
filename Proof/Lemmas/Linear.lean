import Proof.Lemmas.Code

/-! Linear Boolean functions can be compared on the 23 unit words. -/
namespace Golay
def unitW (i : Wire) : Bits := fun j => decide (i = j)
def AdditiveB (f : Bits → Bool) : Prop := ∀ x y, f (bx x y) = (f x ^^ f y)

theorem zero_of_additive {f : Bits → Bool} (hf : AdditiveB f) : f emptyW = false := by
  have h := hf emptyW emptyW
  rw [Bool.xor_self] at h
  exact h

theorem eq_on_basis {f g : Bits → Bool} (hf : AdditiveB f) (hg : AdditiveB g)
    (he : ∀ i, f (unitW i) = g (unitW i)) (w : Bits) : f w = g w := by
  have aux (l : List Wire) (u : Bits) (h : ∀ i, i ∉ l → u i = false) : f u = g u := by
    induction l generalizing u with
    | nil =>
      have e : u = emptyW := funext (fun i => h i (by simp))
      rw [e,zero_of_additive hf,zero_of_additive hg]
    | cons a l ih =>
      cases b : u a with
      | false =>
        apply ih
        intro i hi
        by_cases e : i = a
        · rw [e,b]
        · exact h i (by simp [e,hi])
      | true =>
        have m : ∀ i, i ∉ l → bx u (unitW a) i = false := by
          intro i hi
          by_cases e : i = a
          · simp [e,bx,unitW,b]
          · simp [bx,unitW,Ne.symm e,h i (by simp [e,hi])]
        have p := ih _ m
        rw [hf,hg,he,Bool.xor_left_inj] at p
        exact p
  exact aux wires w (by intro i hi; exact False.elim (hi (List.mem_finRange _)))

theorem dot_comm (x y : Bits) : dot x y = dot y x := by
  apply xorOn_congr; intro i _; exact Bool.and_comm _ _

theorem dot_second (x y z : Bits) : dot x (bx y z) = (dot x y ^^ dot x z) := by
  rw [dot_comm x, dot_comm x y, dot_comm x z]
  exact dot_add _ _ _

def row (j : Fin 12) := bitsOf (3189 <<< j.val)

set_option maxHeartbeats 3000000 in
theorem row_units : ∀ j : Fin 12, ∀ i : Wire, parity (unitW i) j = dot (unitW i) (row j) := by
  decide +kernel

theorem parity_dot (w : Bits) (j : Fin 12) : parity w j = dot w (row j) :=
  eq_on_basis (f:=fun x => parity x j) (g:=fun x => dot x (row j))
    (fun x y => parity_add x y j) (fun x y => dot_add x y _) (row_units j) w

theorem row_diffs : ∀ i j : Fin 12, parity (bx (row i) (row 0)) j = false := by decide +kernel

theorem orth_constant {w : Bits} (h : Orth w) : ConstCheck w (parity w 0) := by
  intro j
  have t := h (bx (row j) (row 0)) (row_diffs j)
  rw [dot_second, ← parity_dot, ← parity_dot] at t
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ t

theorem const_sum {p : Pa} (t : TargetPa p) :
    ConstCheck (bx (Xs p) (Zs p)) (parity (Zs p) 0) := by
  intro j
  rw [parity_add,t.1 j,orth_constant t.2 j,Bool.false_xor]
end Golay
