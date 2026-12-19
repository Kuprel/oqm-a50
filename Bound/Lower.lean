import Bound.Network
import Bound.Charge

/-! A gate-count obstruction with no restriction on depth or on the placement
of single-qubit Cliffords in the Golay circuit model. -/

namespace Bound
open Golay

theorem no_marks {g : Net} (all : ∀ e ∈ g, e.w = 0) (f : Paint) (z : V) :
    load g z = 0 ∧ inside g f = 0 ∧ touch g f = 0 ∧ mass g = 0 := by
  induction g with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e g ih =>
    obtain ⟨a,b,c,d⟩ := ih (fun t h => all _ (List.mem_cons_of_mem _ h))
    simp [all _ List.mem_cons_self,a,b,c,d]

theorem prepare_frame {F : Family} {n : Nat} {ψ : Wave} (h : Realized F n)
    (s : Strong ψ F) (e : exactRay ψ) : ∃ g q, View g q F n ∧ Frame g (wires.map q) ∧ Rigid g (wires.map q) ∧
      g.length + 23 = 3*n := by
  obtain ⟨g,q,v,ends⟩ := h
  have capacity (f : Paint) (b : bw (fun i => f (q i)) ≤ 6) :
      bw (fun i => f (q i)) ≤ cut g f :=
    terminal_cut s e (v.cutBound f) b
  have full (i : Wire) : deg g (q i) = 1 := by
    let f : Paint := fun z => decide (z = q i)
    have one : bw (fun j => f (q j)) = 1 := by
      apply Eq.trans (total_single i _ ?_)
      · simp [f]
      · intro j ne
        have neq : q j ≠ q i := fun he => ne (v.unique _ _ he)
        simp [f,neq]
    have k := capacity f (by omega)
    have le : cut g f ≤ deg g (q i) := by
      apply sum_le; intro t _
      have z (x : V) : hit (q i) x = (f x).toNat := by simp [f,hit,eq_comm]
      rw [z,z]
      cases f t.u <;> cases f t.v <;> decide
    have := ends i; omega
  let L := wires.map q
  have fr : Frame g L := by
    constructor
    · unfold L; rw [List.Nodup,List.pairwise_map]
      have nodup : wires.Nodup := List.nodup_finRange 23
      exact nodup.imp (fun {i j} ne eq => ne (v.unique i j eq))
    · exact fun a ha => by rw [v.plain a ha]; decide
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨full i,(no_marks v.plain (fun _ => false) _).1⟩
    · intro a ha
      apply v.internal
      exact fun i hi => ha (List.mem_map.mpr ⟨i,List.mem_finRange _,hi.symm⟩)
    · intro f
      obtain ⟨_,iz,tz,_⟩ := no_marks v.plain f 0
      have eq : sum L (fun z => (f z).toNat) = bw (fun i => f (q i)) := by
        simp [sum,L,bw,total,over,Function.comp_def]
      rw [iz,tz,eq,Nat.add_zero]
      intro b
      exact Nat.le_trans (Nat.min_le_left _ _) (capacity f b)
  have cov (f : Paint) : covered g L f = bw (fun i => f (q i)) := by
    unfold covered
    rw [(no_marks v.plain f 0).2.2.1,Nat.add_zero]
    simp [L,sum,bw,total,over,Function.comp_def]
  have rigid : Rigid g L := by
    constructor
    · intro f a
      rw [cov] at a
      by_cases h : cut g f ≤ 6
      · exact (seven_cut s e (v.cutBound f) a h).2
      · omega
    · intro f t a b u w z
      rw [cov] at a b z ⊢
      exact same_seven a b (seven_cut s e (v.cutBound f) a u).1
        (seven_cut s e (v.cutBound t) b w).1 z
  have used := v.book
  have sumd : total (fun i => deg g (q i)) = 23 := by
    rw [total_eq (f:=fun i => deg g (q i)) (g:=fun _ => 1) full]
    rfl
  exact ⟨g,q,v,fr,rigid,by omega⟩

theorem size_bound {F : Family} {n : Nat} {ψ : Wave} (h : Realized F n)
    (s : Strong ψ F) (e : exactRay ψ) : 36 ≤ n := by
  obtain ⟨g,q,_,fr,r,used⟩ := prepare_frame h s e
  have graph := sharp_compress fr r
  have len : (wires.map q).length = 23 := by simp [wires]
  omega

theorem lower (c : Circuit) (v : ∀ l ∈ c.layers, l.valid) (e : exactRay (output c)) :
    36 ≤ (c.layers.map (fun l => l.gates.length)).sum := by
  obtain ⟨_,st,h⟩ := represent c.before c.layers v
  exact size_bound h st e

end Bound
