import Proof.Lemmas.Exact

/-! A systematic extension for the family with constant syndrome. Its first
eleven coordinates and one syndrome bit specify a word uniquely, since the
leading coefficient of the check polynomial is one. -/
namespace Golay
def bitsOf (u : Nat) : Bits := fun i => u.testBit i.val
def ConstCheck (w : Bits) (b : Bool) := ∀ j : Fin 12, parity w j = b
def bx (v w : Bits) : Bits := fun i => v i ^^ w i

theorem parity_add (v w : Bits) (j : Fin 12) :
    parity (bx v w) j = (parity v j ^^ parity w j) := by
  let readAt (x : Bits) (k : Nat) :=
    if h : j.val+k < 23 then x ⟨j.val+k,h⟩ else false
  have readxor (k : Nat) : readAt (bx v w) k = (readAt v k ^^ readAt w k) := by
    unfold readAt
    split <;> rfl
  let f (x : Bits) (a : Bool) (k : Nat) := a ^^ readAt x k
  have aux (ks : List Nat) (a b : Bool) :
      ks.foldl (f (bx v w)) (a ^^ b) = (ks.foldl (f v) a ^^ ks.foldl (f w) b) := by
    induction ks generalizing a b with
    | nil => rfl
    | cons i is ih =>
      have inter : ∀ r s t u : Bool, ((r ^^ s) ^^ (t ^^ u)) = ((r ^^ t) ^^ (s ^^ u)) := by decide
      have step : f (bx v w) (a ^^ b) i = (f v a i ^^ f w b i) := by
        unfold f; rw [readxor,inter]
      simp only [List.foldl_cons,step]; exact ih _ _
  exact aux [0,2,4,5,6,10,11] false false

theorem parity_eq (w : Bits) (j : Fin 12) :
    parity w j = (((((((w ⟨j.val,by omega⟩ ^^ w ⟨j.val+2,by omega⟩) ^^
        w ⟨j.val+4,by omega⟩) ^^ w ⟨j.val+5,by omega⟩) ^^ w ⟨j.val+6,by omega⟩) ^^
        w ⟨j.val+10,by omega⟩) ^^ w ⟨j.val+11,by omega⟩)) := by
  have a : j.val < 23 := by omega
  have b : j.val+2 < 23 := by omega
  have c : j.val+4 < 23 := by omega
  have d : j.val+5 < 23 := by omega
  have e : j.val+6 < 23 := by omega
  have f : j.val+10 < 23 := by omega
  have g : j.val+11 < 23 := by omega
  simp [parity,a,b,c,d,e,f,g]

theorem unique_word {u v : Bits} {b : Bool} (hu : ConstCheck u b) (hv : ConstCheck v b)
    (lo : ∀ i : Wire, i.val < 11 → u i = v i) : u = v := by
  have aux (n : Nat) (hn : n < 23) : u ⟨n,hn⟩ = v ⟨n,hn⟩ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < 11
      · exact lo _ small
      let j : Fin 12 := ⟨n-11,by omega⟩
      have jn : j.val+11 = n := by dsimp [j]; omega
      have eq := (hu j).trans (hv j).symm
      rw [parity_eq,parity_eq,
        ih j.val (by omega) (by omega), ih (j.val+2) (by omega) (by omega),
        ih (j.val+4) (by omega) (by omega), ih (j.val+5) (by omega) (by omega),
        ih (j.val+6) (by omega) (by omega), ih (j.val+10) (by omega) (by omega),
        Bool.xor_right_inj] at eq
      rw [show (⟨n,hn⟩ : Wire) = ⟨j.val+11,by omega⟩ from Fin.ext jn.symm]
      exact eq
  exact funext fun i => aux i.val i.isLt

def basisMasks : List Nat :=
  [2422785, 4845570, 3610628, 7221256, 7903248, 5621792, 1009728, 2019456,
    4038912, 8077824, 5405696]
def pivots : Nat → List Nat → Prop
  | n, [] => n = 11
  | n, a::l => (∀ j : Fin 12, parity (bitsOf a) j = false) ∧ a.testBit n = true ∧
      (∀ i : Fin n, a.testBit i.val = false) ∧ pivots (n+1) l

set_option maxRecDepth 4096 in
theorem correct_pivots : pivots 0 basisMasks := by
  simp only [basisMasks,pivots]
  decide

def bitsCount : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => w%2 + bitsCount n (w/2)

theorem bitsCount_eq (n w : Nat) :
    bitsCount n w = ((List.finRange n).map (fun i => (w.testBit i.val).toNat)).sum := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [bitsCount,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    have unit : w%2 = (w.testBit 0).toNat := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one w with h|h <;> rw [h] <;> rfl
    rw [unit,ih]
    congr 1
    apply congrArg List.sum
    apply List.map_eq_map_iff.mpr
    intro i _
    exact congrArg Bool.toNat (Nat.testBit_succ w i.val).symm

theorem bw_ofNat (w : Nat) : bw (bitsOf w) = bitsCount 23 w := (bitsCount_eq 23 w).symm

def checkTree : List Nat → Nat → Nat → Bool
  | [], w, k => (w == 0 || k ≤ bitsCount 23 w)
  | a::l, w, k => checkTree l w k && checkTree l (w ^^^ a) k

theorem extend_distance {w : Bits} {b : Bool} (hw : ConstCheck w b)
    (l : List Nat) (m k n : Nat) (pi : pivots n l) (tree : checkTree l m k = true)
    (sy : ConstCheck (bitsOf m) b) (lo : ∀ i : Wire, i.val < n → w i = bitsOf m i) :
    w = emptyW ∨ k ≤ bw w := by
  induction l generalizing m n with
  | nil =>
    rw [pivots] at pi
    subst n
    rw [unique_word hw sy lo]
    rw [checkTree,Bool.or_eq_true] at tree
    rcases tree with z|t
    · have em : m = 0 := by simpa using z
      left; subst m; funext i; exact Nat.zero_testBit _
    · right; rw [bw_ofNat]; exact of_decide_eq_true t
  | cons a l ih =>
    rw [pivots] at pi
    obtain ⟨even,pivot,lower,ps⟩ := pi
    rw [checkTree,Bool.and_eq_true] at tree
    by_cases e : ∀ i : Wire, i.val = n → w i = bitsOf m i
    · apply ih m (n+1) ps tree.1 sy
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact lo _ h
      · exact e _ h
    · have em : bitsOf (m ^^^ a) = bx (bitsOf m) (bitsOf a) := by
        funext i; exact Nat.testBit_xor m a _
      apply ih (m ^^^ a) (n+1) ps tree.2
      · intro j
        rw [em,parity_add,even,sy,Bool.xor_false]
      · intro i hi
        rw [em]
        change w i = (bitsOf m i ^^ a.testBit i.val)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
        · rw [lower ⟨i.val,h⟩,Bool.xor_false]
          exact lo _ h
        · have ne : w i ≠ bitsOf m i := by
            intro eq
            apply e
            intro j hj
            rw [show j = i from Fin.ext (hj.trans h.symm),eq]
          rw [h,pivot]
          cases h₁ : w i <;> cases h₂ : bitsOf m i <;> simp_all

set_option maxHeartbeats 4000000 in
theorem zero_syndrome_check : checkTree basisMasks 0 8 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem one_syndrome_check : checkTree basisMasks 6531072 7 = true := by decide +kernel

theorem minimal_zero (w : Bits) (hw : dual w) : w = emptyW ∨ 8 ≤ bw w := by
  have z : bitsOf 0 = emptyW := by funext i; exact Nat.zero_testBit _
  apply extend_distance (b:=false) hw _ 0 8 0 correct_pivots zero_syndrome_check
  · rw [z]; exact dual_empty
  · intro i hi; omega

theorem minimal_word (w : Bits) (b : Bool) (hw : ConstCheck w b) : w = emptyW ∨ 7 ≤ bw w := by
  cases b with
  | false =>
    rcases minimal_zero w hw with h|h
    · exact .inl h
    · exact .inr (by omega)
  | true =>
    apply extend_distance hw _ 6531072 7 0 correct_pivots one_syndrome_check
    · unfold ConstCheck; decide
    · intro i hi; omega
end Golay
