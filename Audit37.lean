import lower37.Lower

open Golay

-- Spell out the original circuit assumptions and count without extra predicates.
example (c : Circuit) (v : ∀ l ∈ c.layers, l.valid) (e : exactRay (output c)) :
    37 ≤ (c.layers.map (fun l => l.gates.length)).sum := Bound.lower37 c v e

#check Bound.lower37
#print axioms Bound.lower37
#print axioms Bound.Short.circuit_unit
#print axioms Bound.Short.model
#print axioms Bound.Check.impossible
