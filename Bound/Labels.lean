import Proof.Lemmas.Affine
import Bound.Signal

/-!
A necessary condition for short Hadamard-then-CNOT circuits. The list of
labels can be padded by repetitions and zero. Boolean assignments respecting
all ternary XOR relations are determined by their values on the 23 outputs.
Those output values must be words of the cyclic dual.
-/
namespace Labels
open Golay

abbrev Frame := Wire → Nat

def column (i : Wire) : Nat :=
  [33,191,1028,12,1642,1296,144,777,64,528,1479,520,1074,1413,448,173,
   875,70,736,1808,992,19,1054][i.val]'(by simp)

def Small (u : Frame) := ∀ i, u i < 2^11
def liveW (u : Frame) : List Wire := (List.finRange 23).filter fun i => u i != 0
def live (u : Frame) := (liveW u).length
def Covered (L : List Nat) (u : Frame) := ∀ i, u i ∈ 0 :: L

def Fits (L : List Nat) (f : Nat → Bool) : Prop :=
  f 0 = false ∧ ∀ a ∈ 0 :: L, ∀ b ∈ 0 :: L, a ^^^ b ∈ 0 :: L →
    f (a ^^^ b) = (f a ^^ f b)

def back (d : List Pair) (u : Frame) := d.foldl (fun v p => maskStep p v) u

def rewind (d : List Pair) (w : Bits) :=
  d.foldl (fun v p => put v p.2 (v p.1 ^^ v p.2)) w

theorem inverse (g : List Pair) (w : Bits) : inverseAt g w = rewind g.reverse w := by
  induction g with
  | nil => exact funext (fun i => form_unit w i)
  | cons p g ih =>
    rw [List.reverse_cons,rewind,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change inverseAt (p::g) w = put (rewind g.reverse w) p.2
      (rewind g.reverse w p.1 ^^ rewind g.reverse w p.2)
    rw [← ih]
    funext i
    by_cases e : i = p.2 <;> simp [e,inverseAt,masks,maskStep,put,form_xor]

theorem small_step {u : Frame} (h : Small u) (p : Pair) : Small (maskStep p u) := by
  intro i
  unfold maskStep
  split
  · exact Nat.xor_lt_two_pow (h _) (h _)
  · exact h _

theorem live_step (u : Frame) (p : Pair) :
    live u + (if maskStep p u p.2 = 0 then 0 else 1) ≤ live (maskStep p u) + 1 := by
  let t := (List.finRange 23).erase p.2
  have split (v : Frame) : live v =
      (if v p.2 = 0 then 0 else 1) + (t.filter fun i => v i != 0).length := by
    have h := (List.perm_cons_erase (List.mem_finRange p.2)).filter (fun i => v i != 0)
    unfold live liveW
    rw [h.length_eq]
    by_cases e : v p.2 = 0 <;> simp [e,t,Nat.add_comm]
  have rest : (t.filter fun i => maskStep p u i != 0) = t.filter fun i => u i != 0 := by
    apply List.filter_congr
    intro i hi
    have e : i ≠ p.2 := by
      intro he
      subst i
      exact (List.nodup_finRange 23).not_mem_erase hi
    simp [maskStep,e]
  rw [split u,split (maskStep p u),rest]
  split <;> omega

theorem covered0 (u : Frame) : Covered ((liveW u).map u) u := by
  intro i
  by_cases e : u i = 0
  · simp [e]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨List.mem_finRange _,by simp [e]⟩,rfl⟩)

theorem trace (d : List Pair) (u : Frame) (sm : Small u)
    (ne : ∀ p ∈ d, p.1 ≠ p.2) :
    ∃ L : List Nat, Covered L u ∧ (∀ a ∈ L, a < 2^11) ∧
      L.length + live u ≤ d.length + 2 * live (back d u) ∧
      ∀ f, Fits L f →
        rewind d (fun i => f (u i)) = (fun i => f (back d u i)) ∧
        ((∀ i, f (u i) = false) → ∀ a ∈ L, f a = false) := by
  induction d generalizing u with
  | nil =>
    refine ⟨(liveW u).map u,covered0 _,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact sm _
    · simp [live,back,Nat.two_mul]
    · intro f _hf
      refine ⟨rfl,?_⟩
      intro zero a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact zero _
  | cons p d ih =>
    let v := maskStep p u
    obtain ⟨L,cov,sz,len,go⟩ := ih v (small_step sm _) (fun q h => ne q (List.mem_cons_of_mem _ h))
    let M := if v p.2 = 0 then L else u p.2 :: L
    have inc : L ⊆ M := by unfold M; split <;> simp
    have lift : 0 :: L ⊆ 0 :: M := by
      intro a ha
      rcases List.mem_cons.mp ha with h|h
      · simp [h]
      · exact List.mem_cons_of_mem _ (inc h)
    have sees : Covered M u := by
      intro i
      by_cases t : i = p.2
      · subst i
        unfold M
        split
        next h =>
          have z : u p.1 ^^^ u p.2 = 0 := by simpa [v,maskStep] using h
          have eq : u p.2 = u p.1 := by
            calc
              u p.2 = u p.1 ^^^ (u p.1 ^^^ u p.2) := by simp [← Nat.xor_assoc]
              _ = u p.1 := by simp [z]
          rw [eq]
          simpa [v,maskStep,ne p List.mem_cons_self] using cov p.1
        next => simp
      · have e : v i = u i := by simp [v,maskStep,t]
        rw [← e]
        exact lift (cov i)
    refine ⟨M,sees,?_,?_,?_⟩
    · intro a ha
      unfold M at ha
      split at ha
      · exact sz _ ha
      · rcases List.mem_cons.mp ha with h|h
        · exact h.symm ▸ sm _
        · exact sz _ h
    · have h : M.length = L.length + (if v p.2 = 0 then 0 else 1) := by
        unfold M; split <;> simp_all only [List.length_cons,Nat.add_zero]
      have k := live_step u p
      change live u + (if v p.2 = 0 then 0 else 1) ≤ live v + 1 at k
      rw [List.length_cons,h]
      change _ ≤ _ + 2 * live (back d v)
      omega
    · intro f hf
      have sub : Fits L f := ⟨hf.1,fun a ha b hb h => hf.2 a (lift ha) b (lift hb) (lift h)⟩
      have eq : f (u p.1 ^^^ u p.2) = (f (u p.1) ^^ f (u p.2)) := by
        apply hf.2 _ (sees _) _ (sees _)
        simpa [v,maskStep] using lift (cov p.2)
      have step : put (fun i => f (u i)) p.2 (f (u p.1) ^^ f (u p.2)) =
          fun i => f (v i) := by
        funext i
        by_cases e : i = p.2 <;> simp [put,v,maskStep,e,eq]
      constructor
      · change rewind d (put (fun i => f (u i)) p.2 (f (u p.1) ^^ f (u p.2))) = _
        rw [step]
        exact (go f sub).1
      · intro z a ha
        have zero : ∀ i, f (v i) = false := by
          intro i
          have h := congrFun step i
          simpa [put,z] using h.symm
        have all := (go f sub).2 zero
        unfold M at ha
        split at ha
        · exact all _ ha
        · rcases List.mem_cons.mp ha with h|h
          · exact h.symm ▸ z _
          · exact all _ h

theorem code_iff {s : List Wire} {gs : List (List Pair)} (nd : s.Nodup)
    (ok : exactRay (output (hcx s gs))) (w : Bits) :
    FreeOn s (rewind gs.flatten.reverse w) ↔ dual w := by
  obtain ⟨a,ha,eq⟩ := ok
  have h := grow_cube s [] initial nd initial_cube (by simp)
  rw [List.append_nil] at h
  have k := eq w
  simp only [hcx,output,flat_CX,mask_apply,inverse] at k
  constructor
  · intro f
    apply Classical.byContradiction
    intro bad
    have e := (k.2 bad).symm.trans ((h _).1 f)
    exact (by decide : ((0,0) : Amp) ≠ (1,0)) e
  · intro good
    apply Classical.byContradiction
    intro bad
    exact ha ((k.1 good).symm.trans ((h _).2 bad))

theorem col_small : Small column := by unfold Small; decide +kernel

set_option maxHeartbeats 4000000 in
theorem col_good : ∀ j : Fin 11, ∀ t : Fin 12,
    parity (fun i => (column i).testBit j.val) t = false := by decide +kernel

theorem columns_dual (j : Nat) : dual (fun i => (column i).testBit j) := by
  by_cases e : j < 11
  · exact col_good ⟨j,e⟩
  · have z : (fun i => (column i).testBit j) = emptyW := by
      funext i
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (col_small i)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt e)))
    rw [z]
    unfold dual
    decide +kernel

theorem bits_back (d : List Pair) (u : Frame) (j : Nat) :
    rewind d (fun i => (u i).testBit j) = fun i => (back d u i).testBit j := by
  induction d generalizing u with
  | nil => rfl
  | cons p d ih =>
    have e : put (fun i => (u i).testBit j) p.2 ((u p.1).testBit j ^^ (u p.2).testBit j) =
        fun i => (maskStep p u i).testBit j := by
      funext i
      by_cases h : i = p.2 <;> simp [put,maskStep,h,Nat.testBit_xor]
    change rewind d (put (fun i => (u i).testBit j) p.2
      ((u p.1).testBit j ^^ (u p.2).testBit j)) = _
    rw [e]
    exact ih _

theorem cancel {g : List Pair} (ne : ∀ p ∈ g, p.1 ≠ p.2) (w : Bits) :
    rewind g.reverse (rewind g w) = w := by
  induction g generalizing w with
  | nil => rfl
  | cons p g ih =>
    let z := put w p.2 (w p.1 ^^ w p.2)
    have h := ih (fun q m => ne q (List.mem_cons_of_mem _ m)) z
    rw [List.reverse_cons,rewind,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change put (rewind g.reverse (rewind g z)) p.2
      (rewind g.reverse (rewind g z) p.1 ^^ rewind g.reverse (rewind g z) p.2) = w
    rw [h]
    funext i
    by_cases e : i = p.2
    · simp [e,z,put,ne p List.mem_cons_self]
    · simp [z,put,e]

/-- Add the values on the specified output coordinates to an encoding. -/
theorem addCoordinates {k : Nat} {R : Bits → Bits → Prop} (c : Bound.Code k R)
    (f : Bits → Bits) (l : List Wire) :
    Bound.Code (k + l.length) (fun u v => R u v ∧ ∀ i ∈ l, f u i = f v i) := by
  induction l with
  | nil => exact c.imp (fun _ _ h => ⟨h,by simp⟩)
  | cons i l ih =>
    rw [List.length_cons,← Nat.add_assoc]
    apply (ih.bit (fun u => f u i)).imp
    rintro u v ⟨⟨h,t⟩,e⟩
    refine ⟨h,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact e
    · exact t _ hj

/-- At most 11 independent input wires can vary. Encode the other input
bits directly and the varying bits by the first 11 output coordinates. -/
theorem atMost {s : List Wire} {gs : List (List Pair)}
    (nd : s.Nodup) (ne : ∀ p ∈ gs.flatten, p.1 ≠ p.2)
    (ok : exactRay (output (hcx s gs))) : live (back gs.flatten.reverse column) ≤ 11 := by
  let w := back gs.flatten.reverse column
  let b : Bits := fun i => w i != 0
  have count (l : List Wire) : over l (fun i => (b i).toNat) = (l.filter b).length := by
    induction l with
    | nil => rfl
    | cons i l ih => cases e : b i <;> simp [over_cons,ih,e,Nat.add_comm]
  have eq : bw b = live w := count wires
  let var : Bits → Bits := fun u i => if b i then u i else false
  let F : Bits → Bits := fun u => rewind gs.flatten (var u)
  have backF (u : Bits) : rewind gs.flatten.reverse (F u) = var u := cancel ne _
  have good (u : Bits) : dual (F u) := by
    apply (code_iff nd ok _).mp
    rw [backF]
    intro i hi
    have z : w i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      have h := (code_iff nd ok _).mpr (columns_dual j)
      rw [bits_back] at h
      exact h i hi
    simp [var,b,z]
  obtain ⟨k,bound,c⟩ := Bound.initial_enc b
  let lo := (List.finRange 23).filter (fun i => decide (i.val < 11))
  have ll : lo.length = 11 := by decide +kernel
  have more := addCoordinates c F lo
  have inj : Bound.Code (k + lo.length) (fun u v => u = v) := by
    apply more.imp
    rintro u v ⟨out,low⟩
    have same : F u = F v := unique_word (good u) (good v)
      (fun i h => low i (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩))
    have equal : var u = var v := by rw [← backF,← backF,same]
    funext i
    cases e : b i with
    | false => exact congrArg Prod.snd (out i e)
    | true => simpa [var,e] using congrFun equal i
  have size := inj.size
  change live w ≤ 11
  omega

/-- For distinct initial Hadamards, every exact preparation with
at most 42 CNOTs gives a list of length at most 41. Assignments obeying
the XORs on the list give dual words. The restriction has zero kernel. -/
theorem necessary {s : List Wire} {gs : List (List Pair)}
    (nd : s.Nodup)
    (ne : ∀ p ∈ gs.flatten, p.1 ≠ p.2)
    (cost : gs.flatten.length ≤ 42) (ok : exactRay (output (hcx s gs))) :
    ∃ L : List Nat, L.length ≤ 41 ∧ Covered L column ∧ (∀ a ∈ L, a < 2^11) ∧
      ∀ f, Fits L f → dual (fun i => f (column i)) ∧
        ((∀ i, f (column i) = false) → ∀ a ∈ L, f a = false) := by
  let d := gs.flatten.reverse
  have z (i : Wire) (hi : i ∉ s) : back d column i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    have h := (code_iff nd ok _).mpr (columns_dual j)
    rw [bits_back] at h
    exact h i hi
  have small : live (back d column) ≤ 11 := atMost nd ne ok
  have nde : ∀ p ∈ d, p.1 ≠ p.2 := by simpa [d] using ne
  obtain ⟨L,c,sz,h,t⟩ := trace d column col_small nde
  have len : d.length ≤ 42 := by simpa [d] using cost
  have live23 : live column = 23 := by decide +kernel
  refine ⟨L,by omega,c,sz,?_⟩
  intro f fit
  refine ⟨(code_iff nd ok _).mp ?_,(t f fit).2⟩
  change FreeOn s (rewind d (fun i => f (column i)))
  rw [(t f fit).1]
  intro i hi
  simp [z i hi,fit.1]

def outs := (List.finRange 23).map column

theorem distinct : outs.Nodup ∧ 0 ∉ outs := by decide +kernel

theorem strip {xs L : List Nat} (nd : xs.Nodup) (sub : xs ⊆ L) :
    ∃ A, L.Perm (xs ++ A) := by
  induction xs generalizing L with
  | nil => exact ⟨L,List.Perm.refl _⟩
  | cons x xs ih =>
    have h := List.nodup_cons.mp nd
    have rest : xs ⊆ L.erase x := by
      intro y hy
      have e : y ≠ x := by intro eq; subst y; exact h.1 hy
      exact (List.mem_erase_of_ne e).mpr (sub (List.mem_cons_of_mem _ hy))
    obtain ⟨A,p⟩ := ih h.2 rest
    exact ⟨A,(List.perm_cons_erase (sub List.mem_cons_self)).trans (p.cons x)⟩

/-- Terminal labels are fixed in cyclic order. Extra entries may include
zero or repeat another label. Both are harmless for the XOR equations. -/
def Viable (A : List Nat) : Prop :=
  (∀ a ∈ A, a < 2^11) ∧ ∀ f, Fits (outs ++ A) f →
    dual (fun i => f (column i)) ∧
      ((∀ i, f (column i) = false) → ∀ a ∈ outs ++ A, f a = false)

theorem short {s : List Wire} {gs : List (List Pair)}
    (nd : s.Nodup) (ne : ∀ p ∈ gs.flatten, p.1 ≠ p.2)
    (cost : gs.flatten.length ≤ 42) (ok : exactRay (output (hcx s gs))) :
    ∃ A, A.length ≤ 18 ∧ Viable A := by
  obtain ⟨L,len,cov,sz,property⟩ := necessary nd ne cost ok
  have sub : outs ⊆ L := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_cons.mp (cov i) with e|h
    · exact False.elim (distinct.2 (e ▸ ha))
    · exact h
  obtain ⟨A,p⟩ := strip distinct.1 sub
  have eq := p.length_eq
  rw [List.length_append,show outs.length = 23 by simp [outs]] at eq
  refine ⟨A,by omega,?_,?_⟩
  · exact fun a h => sz a (p.mem_iff.mpr (List.mem_append_right _ h))
  · intro f fit
    have inc : 0 :: L ⊆ 0 :: (outs ++ A) := fun _ h => (p.cons 0).mem_iff.mp h
    have h := property f ⟨fit.1,fun a ha b hb ab => fit.2 a (inc ha) b (inc hb) (inc ab)⟩
    exact ⟨h.1,fun z a ha => h.2 z a (p.mem_iff.mpr ha)⟩

end Labels
