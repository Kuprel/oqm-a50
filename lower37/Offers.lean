import lower37.Link
namespace Bound.Short
variable {g : Net} {l u : Block}

theorem cutCost (g : Net) (u : Block) (nd : u.Nodup)
    (a : ∀ e ∈ g, e.w ≤ 2) : cut g (sel u) ≤ sum u (deg g) := by
  have := (balances a nd).1; omega

theorem credit (G : UnitGraph g l) (sub : u ⊆ l)
    (n : sum u (deg (zeros g)) + 2 = 2*u.length) :
    2 ≤ degree g u ∧ Check.cost (degree g u) ≤ sum u (smallWeight g) := by
  have b := amount_add g u
  have all (x) (h : x ∈ u) := G.degrees x (sub h)
  have sz := sum_le (l:=u) (f:=fun _ => 2) (g:=deg g)
    (fun x h => by have := all x h; omega)
  rw [constant_sum] at sz
  have s : 2 ≤ degree g u := by omega
  refine ⟨s,?_⟩
  by_cases large : 4 ≤ degree g u
  · unfold Check.cost; split <;> first | omega | (split <;> omega)
  suffices ∃ x ∈ u, plainEnds g x = 0 by
    obtain ⟨x,hx,h⟩ := this
    have k := single_term hx (smallWeight g)
    rw [smallWeight,if_pos h] at k
    have d : deg g x ≤ degree g u := by
      rw [deg_both,zero_deg,h,Nat.zero_add]
      exact single_term hx _
    unfold Check.cost; (repeat' split) <;> omega
  apply Classical.byContradiction; intro ne
  have nz x (h : x ∈ u) : plainEnds g x ≠ 0 := fun eq => ne ⟨x,h,eq⟩
  have w := sum_eq (l:=u) (f:=deg g) (g:=fun _ => 3) (fun x h =>
    (all x h).resolve_right (fun q => nz x h q.2))
  have k := sum_le (l:=u) (f:=fun _ => 1) (g:=deg (zeros g))
    (fun x h => by rw [zero_deg]; exact Nat.pos_of_ne_zero (nz x h))
  rw [constant_sum] at w k; omega

/-- At most one block is a union of components. A tree supplying at
least four unit ports has two distinct leaves, each with two unit ports. -/
theorem findEnds (G : UnitGraph g l) (sub : u ⊆ l) (_nd : u.Nodup)
    (t : Tree (zeros g) u) (big : 4 ≤ degree g u) :
    ∃ x y r, (x::y::r).Perm u ∧ deg (zeros g) x = 1 ∧ deg (zeros g) y = 1 := by
  have n := t.2.1
  have s := amount_add g u
  have b := sum_le (l:=u) (f:=deg g) (g:=fun _ => 3) (fun x hx => by
    have := G.degrees _ (sub hx); omega)
  rw [constant_sum] at b
  have pos (x) (h : x ∈ u) := (t.2.2 x h).resolve_right (by omega)
  have take (v : Block) (h : v ⊆ u) (lt : sum v (deg (zeros g)) < 2*v.length) :
      ∃ x ∈ v, deg (zeros g) x = 1 := by
    apply Classical.byContradiction; intro no
    have k := sum_le (l:=v) (f:=fun _ => 2) (g:=deg (zeros g)) (fun x hx => by
      have ne : deg (zeros g) x ≠ 1 := fun e => no ⟨x,hx,e⟩
      have := pos _ (h hx); omega)
    rw [constant_sum] at k; omega
  obtain ⟨x,hx,h⟩ := take u (fun _ h => h) (by omega)
  have p := (List.perm_cons_erase hx).symm
  have k := p.length_eq
  rw [List.length_cons] at k
  rw [← sum_perm p,sum_cons] at n
  obtain ⟨y,hy,j⟩ := take (u.erase x) (fun _ hy => p.subset (List.mem_cons_of_mem _ hy)) (by omega)
  exact ⟨x,y,_,((List.perm_cons_erase hy).symm.cons x).trans p,h,j⟩

structure Offer (g : Net) (u : Block) (ex : Nat) (a b : Block) : Prop where
  subset : ∃ r, (a++b++r).Perm u
  first : sum a (deg (zeros g)) ≤ 1 ∧ sum a (deg g) ≤ 3
  second : sum b (deg (zeros g)) ≤ 1 ∧ sum b (deg g) ≤ 3
  high : 4 ≤ degree g u → ex = 0 → degree g a = 2 ∧ degree g b = 2

theorem offer (G : UnitGraph g l) (sub : u ⊆ l) (nd : u.Nodup) {ex : Nat}
    (t : ex = 0 → Tree (zeros g) u) : ∃ a b, Offer g u ex a b := by
  by_cases yes : 4 ≤ degree g u ∧ ex = 0
  · obtain ⟨x,y,r,p,h,j⟩ := findEnds G sub nd (t yes.2) yes.1
    have aux (v) (hv : v ∈ x::y::r) (e : deg (zeros g) v = 1) :
        sum [v] (deg (zeros g)) ≤ 1 ∧ sum [v] (deg g) ≤ 3 ∧ degree g [v] = 2 := by
      have z := G.degrees v (sub (p.subset hv))
      have b := deg_both g v
      have := zero_deg g v
      simp only [degree,sum_cons,sum_nil]; omega
    have f := aux x (by simp) h
    have s := aux y (by simp) j
    exact ⟨[x],[y],⟨r,p⟩,⟨f.1,f.2.1⟩,⟨s.1,s.2.1⟩,fun _ _ => ⟨f.2.2,s.2.2⟩⟩
  · exact ⟨[],[],⟨u,List.Perm.refl u⟩,by simp,by simp,fun h e => False.elim (yes ⟨h,e⟩)⟩

end Bound.Short
