import Finite.Plan
import Proof.Lemmas.Affine
import Bound.Lower
import Bound.Labels
import Bound.PruneData
import Bound.Stars

/-!
# CNOT counts for the cyclic Golay logical zero

The circuit model, amplitude semantics, Hadamard–CNOT reduction and depth
obstruction come from Anson Ye's `golay-depth-five`, v1.0.0. See Proof/NOTICE.md.
The row reduction below is proved sound for arbitrary lists of binary masks.
The finite checks on the schedules use the Lean kernel.
-/

namespace A50
open Golay

def countCX (c : Circuit) : Nat := (c.layers.map (fun l => l.gates.length)).sum

/-- The upper-bound predicate for A50, including valid matchings and exact amplitudes. -/
def Achievable (depth budget : Nat) : Prop :=
  ∃ c : Circuit, c.layers.length ≤ depth ∧ countCX c ≤ budget ∧
    (∀ l ∈ c.layers, l.valid) ∧ exactRay (output c)

/-- The label search is a necessary test for all valid H-then-CNOT
preparations at budget 42, independent of the number of initial H gates. -/
theorem auxiliary_limit {s : List Wire} {gs : List (List Pair)}
    (nd : s.Nodup) (valid : ∀ l ∈ (hcx s gs).layers, l.valid)
    (cost : countCX (hcx s gs) ≤ 42) (ok : exactRay (output (hcx s gs))) :
    ∃ A, A.length ≤ 18 ∧ Labels.Viable A := by
  apply Labels.short nd _ _ ok
  · intro p hp
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hp
    have good : (l.flatMap (fun q => [q.1,q.2])).Nodup :=
      valid ⟨l,[]⟩ (List.mem_map.mpr ⟨l,hl,rfl⟩)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
    rw [List.flatMap_append,List.flatMap_cons] at good
    have h := (List.nodup_append.mp (List.nodup_append.mp good).2.1).1
    simpa using h
  · simpa [countCX,hcx,List.map_map,Function.comp_def,List.length_flatten] using cost

/-- A mask is a parity equation on the 23 output bits. -/
def Satisfies (w : Bits) (ms : List Nat) : Prop := ∀ a ∈ ms, form w a = false

def clearWith (j p a : Nat) : Nat := if a.testBit j then a ^^^ p else a

/-- Move one pivot to the front and use it to clear column j in the remaining rows.
The leading-bit test skips earlier pivots when sweeping from high to low. -/
def pivot (ms : List Nat) (j : Nat) : List Nat :=
  match ms.find? (fun p => p >>> j == 1) with
  | none => ms
  | some p => p :: (ms.erase p).map (clearWith j p)

theorem pivot_iff (w : Bits) (ms : List Nat) (j : Nat) :
    Satisfies w (pivot ms j) ↔ Satisfies w ms := by
  unfold pivot
  cases h : ms.find? (fun p => p >>> j == 1) with
  | none => rfl
  | some p =>
    have hp : p ∈ ms := List.mem_of_find?_eq_some h
    have eq (z : form w p = false) (a : Nat) : form w (clearWith j p a) = form w a := by
      unfold clearWith
      split
      · rw [form_xor, z, Bool.xor_false]
      · rfl
    constructor
    · intro hs a ha
      have z := hs p List.mem_cons_self
      by_cases e : a = p
      · exact e.symm ▸ z
      · rw [← eq z a]
        exact hs _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨a, (List.mem_erase_of_ne e).mpr ha, rfl⟩))
    · intro hs a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a
        exact hs p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
      rw [eq (hs p hp)]
      exact hs b (List.mem_of_mem_erase hb)

theorem sweep_iff (w : Bits) (ms js : List Nat) :
    Satisfies w (js.foldl pivot ms) ↔ Satisfies w ms := by
  induction js generalizing ms with
  | nil => rfl
  | cons j js ih => exact (ih _).trans (pivot_iff w ms j)

def reduceChecks (ms : List Nat) : List Nat :=
  [22,21,20,19,18,17,16,15,14,13,12,11].foldl pivot ms

/-- The coefficients 0,2,4,5,6,10,11 encode the integer 3189. -/
def checks : List Nat := (List.finRange 12).map fun j => 3189 <<< j.val

theorem checks_iff (w : Bits) : Satisfies w checks ↔ dual w := by
  constructor
  · intro h j
    rw [parity_dot]
    exact h _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
  · intro h a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (parity_dot w j).symm.trans (h j)

/-- Pull the equations of the initially zero wires back along the inverse circuit. -/
def pulled (s : List Wire) (g : List (List Pair)) : List Nat :=
  ((List.finRange 23).filter fun i => decide (i ∉ s)).map (masks g.flatten)

theorem pulled_iff (w : Bits) (s : List Wire) (g : List (List Pair)) :
    Satisfies w (pulled s g) ↔ FreeOn s (inverseAt g.flatten w) := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr
      ⟨List.mem_finRange _, decide_eq_true hi⟩, rfl⟩)
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h i (of_decide_eq_true (List.mem_filter.mp hi).2)

theorem certified (s : List Wire) (g : List (List Pair)) (nd : s.Nodup)
    (eq : reduceChecks (pulled s g) = reduceChecks checks) :
    exactRay (output (hcx s g)) := by
  apply hcx_ray s g nd
  intro w
  rw [← pulled_iff, ← checks_iff]
  apply Iff.trans (sweep_iff w (pulled s g) [22,21,20,19,18,17,16,15,14,13,12,11]).symm
  change Satisfies w (reduceChecks (pulled s g)) ↔ _
  rw [eq]
  exact sweep_iff _ _ _

namespace Five

def plusWires : List Wire := [1,14,12,15,16,21,0,17,22,20,4]

def rounds : List (List Pair) :=
  [[(1,19),(14,6),(12,11),(15,3),(16,13),(21,10),(0,8),(17,5),(22,9),(20,7),(4,2)],
   [(7,8),(9,11),(6,13),(2,14),(10,4),(16,3),(0,22),(15,21),(19,20),(5,1),(12,18)],
   [(13,0),(3,5),(1,6),(22,15),(20,18),(11,2),(21,7),(10,12),(4,17)],
   [(21,1),(8,3),(0,10),(14,12),(2,20),(17,22)],
   [(5,2),(6,4),(22,7),(3,9),(12,16),(20,17),(18,21)]]

def circuit := hcx plusWires rounds

theorem widths : circuit.layers.map (fun l => l.gates.length) = [11,11,9,6,7] := rfl

theorem matching : ∀ l ∈ circuit.layers, l.valid := by
  simp only [circuit,hcx,rounds,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, Layer.valid]
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem certificate : reduceChecks (pulled plusWires rounds) = reduceChecks checks := by
  decide +kernel

theorem correct : exactRay (output circuit) :=
  certified plusWires rounds (by unfold plusWires; decide) certificate

theorem witness : circuit.layers.length = 5 ∧ countCX circuit = 44 ∧
    (∀ l ∈ circuit.layers, l.valid) ∧ exactRay (output circuit) :=
  ⟨rfl,rfl,matching,correct⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem deletion_certificate : Prune.audit rounds.flatten Prune.fiveData = true := by
  decide +kernel

/-- The only successful subsequence uses every CNOT, even after changing all
single-qubit gates before and after the sequence. -/
theorem no_deletion {g : List Pair} (sub : g.Sublist rounds.flatten)
    (s t : List Local) (sol : exactRay (Prune.prepare s g t)) : g = rounds.flatten :=
  Prune.minimal deletion_certificate sub s t sol

end Five

theorem five_layers : Achievable 5 44 :=
  ⟨Five.circuit, Nat.le_refl _, Nat.le_refl _, Five.matching, Five.correct⟩

/-- The count at depth five is an upper bound. The depth itself is optimal by Ye. -/
theorem minimum_depth : Opt 5 := by
  refine ⟨⟨Five.circuit, Nat.le_refl _, Five.matching, Five.correct⟩, ?_⟩
  rintro d lt ⟨c,hc,v,e⟩
  exact no_four ⟨c,by omega,v,e⟩

/- A second witness, matching the previously established count at six layers. -/
namespace Six

def plusWires : List Wire := [4,8,10,0,15,22,3,2,7,16,19]

def rounds : List (List Pair) :=
  [[(4,5),(8,13),(0,1),(15,17),(22,11),(3,20),(2,6),(7,18),(16,14),(19,21)],
   [(6,14),(11,21),(17,20),(19,13),(3,2),(8,18),(1,5),(10,22),(4,12),(16,9)],
   [(7,1),(20,11),(9,13),(22,12),(5,17),(18,6)],
   [(13,3),(6,5),(20,7),(17,9),(1,15),(2,22),(12,16)],
   [(2,0),(10,6),(3,12),(21,17),(16,20)],
   [(11,2),(5,16),(12,18),(6,19),(17,22)]]

def circuit := hcx plusWires rounds

theorem widths : circuit.layers.map (fun l => l.gates.length) = [10,10,6,7,5,5] := rfl

theorem matching : ∀ l ∈ circuit.layers, l.valid := by
  simp only [circuit,hcx,rounds,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, Layer.valid]
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem certificate : reduceChecks (pulled plusWires rounds) = reduceChecks checks := by
  decide +kernel

theorem correct : exactRay (output circuit) :=
  certified plusWires rounds (by unfold plusWires; decide) certificate

theorem witness : circuit.layers.length = 6 ∧ countCX circuit = 43 ∧
    (∀ l ∈ circuit.layers, l.valid) ∧ exactRay (output circuit) :=
  ⟨rfl,rfl,matching,correct⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem deletion_certificate : Prune.audit rounds.flatten Prune.sixData = true := by
  decide +kernel

/-- The only successful subsequence uses every CNOT, even after changing all
single-qubit gates before and after the sequence. -/
theorem no_deletion {g : List Pair} (sub : g.Sublist rounds.flatten)
    (s t : List Local) (sol : exactRay (Prune.prepare s g t)) : g = rounds.flatten :=
  Prune.minimal deletion_certificate sub s t sol

end Six

theorem six_layers : Achievable 6 43 :=
  ⟨Six.circuit, Nat.le_refl _, Nat.le_refl _, Six.matching, Six.correct⟩

theorem below_five {d b : Nat} (hd : d < 5) : ¬ Achievable d b := by
  rintro ⟨c,hc,_,v,e⟩
  exact minimum_depth.2 d hd ⟨c,hc,v,e⟩

/-- A certified upper bound at every feasible depth. -/
theorem upper {d : Nat} (hd : 5 ≤ d) : Achievable d (if d = 5 then 44 else 43) := by
  by_cases h : d = 5
  · subst d
    exact five_layers
  · rw [if_neg h]
    obtain ⟨c,hc,b,v,e⟩ := six_layers
    exact ⟨c,by omega,b,v,e⟩

/-- This applies to any number of layers, with arbitrary intervening local Cliffords. -/
theorem count_lower (c : Circuit) (v : ∀ l ∈ c.layers, l.valid)
    (e : exactRay (output c)) : 35 ≤ countCX c :=
  Bound.lower c v e

theorem budget_lower {d b : Nat} (h : Achievable d b) : 35 ≤ b := by
  obtain ⟨c,_,u,v,e⟩ := h
  exact Nat.le_trans (count_lower c v e) u

theorem bounds (d : Nat) :
    (d < 5 → ∀ b, ¬ Achievable d b) ∧
    (5 ≤ d → Achievable d (if d = 5 then 44 else 43)) ∧
    (∀ b, Achievable d b → 35 ≤ b) :=
  ⟨fun h _ => below_five h, upper, fun _ => budget_lower⟩


/-- The local frames range over 24 choices per wire and the stages are nonempty.
The number of stages is bounded by the budget even without a depth constraint. -/
def Search (d b : Nat) : Prop :=
  ∃ (first : Compact.Block) (r : List Compact.Stage),
    r.length ≤ min d b ∧ (∀ t ∈ r, t.legal) ∧
    let c : Circuit := ⟨Compact.expand first, r.map Compact.Stage.read⟩
    countCX c ≤ b ∧ exactRay (output c)

theorem finite_search (d b : Nat) : Achievable d b ↔ Search d b := by
  constructor
  · rintro ⟨⟨s,l⟩,dep,num,v,e⟩
    obtain ⟨B,r,h,a,z,k,p⟩ := Compact.pack l v s
    change Compact.size l ≤ b at num
    change l.length ≤ d at dep
    exact ⟨B,r,Nat.le_min.mpr ⟨Nat.le_trans a dep,Nat.le_trans z num⟩,h,
      Nat.le_trans (Nat.le_of_eq k) num,(p initial initial (Compact.same _)).exact e⟩
  · rintro ⟨B,r,h,v,k,e⟩
    refine ⟨⟨Compact.expand B,r.map Compact.Stage.read⟩,?_,k,?_,e⟩
    · simpa using Nat.le_trans h (Nat.min_le_left _ _)
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact (v a ha).1

/-- Any solution to the 42-CNOT question occurs in this single finite problem. -/
theorem forty_two : (∃ d, Achievable d 42) ↔ Search 42 42 := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨B,r,hr,k⟩ := (finite_search d 42).mp h
    exact ⟨B,r,by omega,k⟩
  · exact fun h => ⟨42,(finite_search 42 42).mpr h⟩

/-- The exact feasible region at larger depths is already attained by depth 42. -/
theorem stabilizes {d b : Nat} (hd : 42 ≤ d) : Achievable d b ↔ Achievable 42 b := by
  by_cases hb : b ≤ 42
  · rw [finite_search,finite_search]
    unfold Search
    rw [Nat.min_eq_right (Nat.le_trans hb hd),Nat.min_eq_right hb]
  · have a (u : Nat) (hu : 42 ≤ u) : Achievable u b := by
      obtain ⟨c,h,k,v,e⟩ := six_layers
      exact ⟨c,by omega,by omega,v,e⟩
    exact iff_of_true (a d hd) (a 42 (Nat.le_refl _))

/-- The two exclusions that would certify the current pair of counts as optimal.
Neither exclusion is assumed in any of the unconditional results. -/
theorem records_iff :
    (∀ d b, Achievable d b ↔ (d = 5 ∧ 44 ≤ b) ∨ (6 ≤ d ∧ 43 ≤ b)) ↔
    (¬ Search 42 42 ∧ ¬ Search 5 43) := by
  constructor
  · intro h
    rw [← finite_search,← finite_search,h,h]
    omega
  · rintro ⟨no42,no43⟩ d b
    constructor
    · intro h
      have hd : 5 ≤ d := Nat.le_of_not_gt (fun lt => below_five lt h)
      obtain ⟨c,dep,cost,v,e⟩ := h
      have k : 43 ≤ b := by
        apply Nat.le_of_not_gt
        intro low
        exact no42 (forty_two.mp ⟨d,c,dep,by omega,v,e⟩)
      by_cases eq : d = 5
      · left
        refine ⟨eq,Nat.le_of_not_gt ?_⟩
        intro low
        exact no43 ((finite_search 5 43).mp ⟨c,by omega,by omega,v,e⟩)
      · right;omega
    · intro h
      obtain ⟨c,dep,cost,v,e⟩ := upper (d:=d) (by omega)
      exact ⟨c,dep,by split at cost <;> omega,v,e⟩

end A50
