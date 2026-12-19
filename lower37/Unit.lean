import lower37.Expand

namespace Bound.Short
open Golay

structure UnitGraph (g : Net) (l : List V) : Prop where
  nd : l.Nodup
  ends : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l
  wt : mass g = 23
  count : l.length + 13 = g.length
  degrees : ∀ x ∈ l, deg g x = 3 ∨ (deg g x = 2 ∧ plainEnds g x = 0)
  cheap : sum l (smallWeight g) ≤ 7
  units : ∀ e ∈ g, e.w ≤ 1
  cuts : ∀ f, (inside g f ≤ 6 → min (touch g f) 6 ≤ cut g f) ∧
    (inside g f ≤ 7 → 7 ≤ touch g f → 6 ≤ cut g f) ∧
    (inside g f ≤ 7 → cut g f ≤ 8 → touch g f ≤ cut g f + 1) ∧
    (inside g f ≤ 11 → inside g f ≥ 8 → 6 ≤ cut g f) ∧
    (inside g f ≤ 10 → 10 ≤ touch g f → 8 ≤ cut g f)

theorem circuit_unit (c : Circuit) (v : ∀ l ∈ c.layers, l.valid) (e : exactRay (output c))
    (fewGates : (c.layers.map (fun l => l.gates.length)).sum ≤ 36) :
    ∃ g l, UnitGraph g l := by
  have sz := lower c v e
  obtain ⟨F,s,h⟩ := represent c.before c.layers v
  obtain ⟨g,q,u,fr,r,used⟩ := prepare_frame h s e
  obtain ⟨a,ca,ra,ta,wa,la⟩ := reduce fr r (start q u.plain u.cutBound)
  have len : (wires.map q).length = 23 := by simp [wires]
  have zero := (no_marks u.plain (fun _ => false) 0).2.2.2
  have wt : mass a = 23 := by omega
  have length : a.length = 39 := by omega
  obtain ⟨l,G⟩ := graph ca ra s e ta
  have f : Field F a l := ⟨G.nd,G.ends,ta,ca.maxW,wt,by have := sizes G; omega,
    fun x hx => .inl (G.deg3 x hx),density G wt length⟩
  obtain ⟨b,t,B,le⟩ := expand f
  refine ⟨b,t,B.nd,B.ends,B.wt,B.count,B.degrees,by have := B.cheap; omega,le,?_⟩
  intro p
  have it : inside b p ≤ touch b p := by
    apply sum_le; intro a _
    cases p a.u <;> cases p a.v <;> simp
  have z := restrict s e B.rt B.le 1 le p
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hi
    obtain ⟨x,eq,en⟩ := (z (min (touch b p) 6) (by omega) (by omega)).1
    have := terminal_cut s e en (by omega); omega
  · intro lo hi
    obtain ⟨x,eq,en⟩ := (z 7 lo hi).1
    by_cases ht : cut b p ≤ 6
    · exact (seven_cut s e en eq ht).2
    · omega
  · intro lo hi; apply Nat.le_of_not_gt; intro lt
    have := (z (max (inside b p) (cut b p+2)) (by omega) (by omega)).2 (by omega) (by omega)
    omega
  · intro hi lo
    obtain ⟨x,eq,en⟩ := (z _ (Nat.le_refl _) it).1
    by_cases h : bw x ≤ 10
    · have := capacity s e en h
      omega
    · have nz : ∃ i, x i = true := by
        apply Classical.byContradiction; intro n
        have : bw x = 0 := total_zero _ (fun i => by
          cases k : x i with
          | false => rfl
          | true => exact False.elim (n ⟨i,k⟩))
        omega
      obtain ⟨i,hx⟩ := nz
      let y : Bits := fun j => if j = i then false else x j
      have sh := en.shift (t:=y) i (by intro j ne; simp [y,ne])
      have t' : bw y + 1 = bw x := by
        unfold bw; rw [total_erase i,total_erase i (fun j => (x j).toNat)]
        have e' : over (wires.erase i) (fun j => (y j).toNat) =
            over (wires.erase i) (fun j => (x j).toNat) := by
          apply over_congr; intro j hj
          have ne : j ≠ i := fun k => (List.nodup_finRange 23).not_mem_erase (k ▸ hj)
          simp [y,ne]
        rw [e']; simp [hx,y,Nat.add_comm]
      have := capacity s e sh (by omega)
      rw [show diff (x i) (y i) = 1 by simp [diff,hx,y]] at this; omega
  · intro lo hi
    obtain ⟨x,eq,en⟩ := (z 10 lo hi).1
    have := capacity s e en (by omega); omega

end Bound.Short
#print axioms Bound.Short.circuit_unit
