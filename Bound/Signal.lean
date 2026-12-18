import Bound.Basic
import Proof.Lemmas.Lower

/-!
A cut can transmit one bit per crossing CNOT about a Pauli label. Moving
one qubit from the hidden side to the visible side reveals at most two bits.
The proof only counts distinguishable labels and needs no entropy library.
-/
namespace Bound
open Golay

abbrev Family := Bits → Pa

def Code (k : Nat) (R : Bits → Bits → Prop) : Prop :=
  ∃ enc : Bits → Nat, (∀ u, enc u < 2^k) ∧ ∀ u v, enc u = enc v → R u v

theorem Code.imp {k : Nat} {R S : Bits → Bits → Prop} (c : Code k R)
    (f : ∀ u v, R u v → S u v) : Code k S := by
  obtain ⟨e,n,h⟩ := c
  exact ⟨e,n,fun u v he => f u v (h u v he)⟩

theorem Code.bit {k : Nat} {R : Bits → Bits → Prop} (c : Code k R)
    (b : Bits → Bool) : Code (k+1) (fun u v => R u v ∧ b u = b v) := by
  obtain ⟨e,n,h⟩ := c
  refine ⟨fun u => 2 * e u + (b u).toNat,?_,?_⟩
  · intro u
    change 2 * e u + (b u).toNat < 2^ (k+1)
    rw [Nat.pow_succ]
    have := n u
    cases b u <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  · intro u v he
    change 2 * e u + (b u).toNat = 2 * e v + (b v).toNat at he
    have t : e u = e v ∧ b u = b v := by
      cases x : b u <;> cases y : b v <;> simp [x,y] at he ⊢ <;> omega
    exact ⟨h u v t.1,t.2⟩

theorem Code.size {k : Nat} (c : Code k (fun u v => u = v)) : 23 ≤ k := by
  obtain ⟨e,n,h⟩ := c
  let l := List.range (2^23)
  have inj (a b : Nat) (ha : a ∈ l) (hb : b ∈ l) (he : e (bitsOf a) = e (bitsOf b)) :
      a = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 23
    · exact congrFun (h _ _ he) ⟨i,hi⟩
    · have m := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hi)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp ha) m),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (List.mem_range.mp hb) m)]
  have nd : (l.map (fun a => e (bitsOf a))).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have pair : l.Nodup := List.nodup_range
    exact pair.imp_of_mem (fun {a b} ha hb ne eq => ne (inj a b ha hb eq))
  have sub : l.map (fun a => e (bitsOf a)) ⊆ List.range (2^k) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (n _)
  have z := nd.length_le_of_subset sub
  simp only [List.length_map,l,List.length_range] at z
  by_cases hk : k ≤ 22
  · have := Nat.pow_le_pow_right (n:=2) (by decide) hk
    omega
  · omega

def outside (F : Family) (s u v : Bits) := ∀ i, s i = false → F u i = F v i
def Enc (F : Family) (s : Bits) (cost : Nat) :=
  ∃ k : Nat, k + bw s ≤ 23 + cost ∧ Code k (outside F s)

def start : Family := fun u i => (false,u i)

theorem initial_enc (s : Bits) : Enc start s 0 := by
  have aux (l : List Wire) : ∃ k, k + over l (fun i => (s i).toNat) = l.length ∧
      Code k (fun u v => ∀ i ∈ l, s i = false → u i = v i) := by
    induction l with
    | nil => exact ⟨0,rfl,fun _ => 0,fun _ => Nat.zero_lt_one,by simp⟩
    | cons i l ih =>
      obtain ⟨k,h,c⟩ := ih
      cases b : s i with
      | true =>
        refine ⟨k,?_,c.imp ?_⟩
        · simp only [over_cons,b,Bool.toNat_true,List.length_cons]; omega
        · intro u v t j hj z
          rcases List.mem_cons.mp hj with rfl|e
          · simp [z] at b
          · exact t _ e z
      | false =>
        refine ⟨k+1,?_,(c.bit (fun u => u i)).imp ?_⟩
        · simp only [over_cons,b,Bool.toNat_false,List.length_cons]; omega
        · intro u v t j hj z
          rcases List.mem_cons.mp hj with rfl|e
          · exact t.2
          · exact t.1 _ e z
  obtain ⟨k,h,c⟩ := aux wires
  have len : wires.length = 23 := by simp [wires]
  refine ⟨k,by unfold bw total; omega,c.imp ?_⟩
  intro u v t j hj
  exact Prod.ext rfl (t j (List.mem_finRange j) hj)

theorem Enc.localOps {F : Family} {s : Bits} {z : Nat} (h : Enc F s z)
    (l : List Local) : Enc (fun u => localsP (F u) l) s z := by
  induction l generalizing F with
  | nil => exact h
  | cons o l ih =>
    apply ih (F:=fun u => oneP (F u) o)
    obtain ⟨k,hk,c⟩ := h
    refine ⟨k,hk,c.imp ?_⟩
    intro u v t i hi
    cases o <;> simp [oneP,t i hi]

theorem Enc.gate {F : Family} {s : Bits} {z : Nat} (h : Enc F s z)
    (a b : Wire) :
    Enc (fun u => cxP (F u) (a,b)) s (diff (s a) (s b) + z) := by
  obtain ⟨k,hk,c⟩ := h
  cases ca : s a <;> cases cb : s b
  · refine ⟨k,by simpa [diff] using hk,c.imp ?_⟩
    intro u v t i hi
    simp [cxP,t a ca,t b cb,t i hi]
  · refine ⟨k+1,by simp [diff];omega,(c.bit (fun u => (F u b).2)).imp ?_⟩
    intro u v t i hi
    have nb : i ≠ b := by intro e; subst i; simp [hi] at cb
    simp [cxP,ctrl,nb,t.1 a ca,t.1 i hi,t.2]
  · refine ⟨k+1,by simp [diff];omega,(c.bit (fun u => (F u a).1)).imp ?_⟩
    intro u v t i hi
    have na : i ≠ a := by intro e; subst i; simp [hi] at ca
    simp [cxP,targ,na,t.1 b cb,t.1 i hi,t.2]
  · refine ⟨k,by simpa [diff] using hk,c.imp ?_⟩
    intro u v t i hi
    have na : i ≠ a := by intro e; subst i; simp [hi] at ca
    have nb : i ≠ b := by intro e; subst i; simp [hi] at cb
    simp [cxP,na,nb,t i hi]

theorem Enc.shift {F : Family} {s t : Bits} {z : Nat} (h : Enc F s z)
    (i : Wire) (agree : ∀ j, j ≠ i → s j = t j) :
    Enc F t (diff (s i) (t i) + z) := by
  obtain ⟨k,hk,c⟩ := h
  have bal : bw s + (t i).toNat = bw t + (s i).toNat := by
    have e : over (wires.erase i) (fun j => (s j).toNat) =
        over (wires.erase i) (fun j => (t j).toNat) := by
      apply over_congr; intro j hj
      rw [agree j (by intro eq; subst j; exact (List.nodup_finRange _).not_mem_erase hj)]
    unfold bw
    rw [total_erase i,total_erase i (fun j => (t j).toNat),e]; omega
  by_cases e : s i = true ∧ t i = false
  · refine ⟨k+2,?_,((c.bit (fun u => (F u i).1)).bit (fun u => (F u i).2)).imp ?_⟩
    · rw [e.1,e.2] at bal ⊢
      simp [diff] at bal ⊢; omega
    · intro u v p j hj
      by_cases ne : j = i
      · subst j; exact Prod.ext p.1.2 p.2
      · exact p.1.1 j ((agree j ne).trans hj)
  · refine ⟨k,?_,c.imp ?_⟩
    · cases a : s i <;> cases b : t i <;> simp [diff,a,b] at e bal ⊢ <;> omega
    · intro u v p j hj
      apply p
      by_cases ne : j = i
      · subst j; cases z : s i
        · rfl
        · exact False.elim (e ⟨z,hj⟩)
      exact (agree j ne).trans hj

end Bound
