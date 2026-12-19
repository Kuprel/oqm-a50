import lower37.Model
import lower37.Certificate

/-! Unconditional lower bound for the same gate model as Bound.lower. -/
namespace Bound
open Golay

/-- A circuit preparing the exact Golay logical zero requires at least 37
CNOTs, at every depth and with arbitrary interleaved single-qubit Cliffords. -/
theorem lower37 (c : Circuit) (v : ∀ l ∈ c.layers, l.valid) (e : exactRay (output c)) :
    37 ≤ (c.layers.map (fun l => l.gates.length)).sum := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨_,_,G⟩ := Short.circuit_unit c v e (by omega)
  obtain ⟨_,_,_,B⟩ := Short.create G
  exact Check.impossible _ (Short.model B (Short.coordinates B))

end Bound
#print axioms Bound.lower37
