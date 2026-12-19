import lower37.Offers

namespace Bound.Short
def atB (L : Blocks) (i : Nat) := (L[i]?).getD []
theorem at_mem {L : Blocks} {i : Nat} (h : i < L.length) : atB L i ∈ L := by
  simp [atB,List.getElem?_eq_getElem h]
@[simp] theorem at_head (x : Block) (L : Blocks) : atB (x::L) 0 = x := rfl
@[simp] theorem at_tail (x : Block) (L : Blocks) (i : Nat) :
    atB (x::L) (i+1) = atB L i := rfl

theorem at_range (L : Blocks) : (List.range L.length).map (atB L) = L := by
  apply List.ext_getElem
  · simp
  · intro i a b; simp [atB,List.getElem?_eq_getElem b]

structure Ordered (g : Net) (d : Block → Nat) (L : Blocks) : Prop where
  sorted : ∀ i j, i ≤ j → j < L.length → d (atB L i) ≤ d (atB L j)
  ties : ∀ i a b, i < a → a < b → b < L.length → d (atB L a) = d (atB L b) →
    (∀ k, k < i → link g (atB L k) (atB L a) = link g (atB L k) (atB L b)) →
    link g (atB L i) (atB L b) ≤ link g (atB L i) (atB L a)

theorem firstBlock (L : Blocks) (d : Block → Nat) (ne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, d x ≤ d y := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨u,hu,h⟩ := best (fun z => z ∈ L) (fun z => sum L d - d z) (sum L d)
    ⟨x,hx⟩ (fun _ _ => Nat.sub_le _ _)
  exact ⟨u,hu,fun y hy => by
    have := h y hy; have := single_term hu d; have := single_term hy d; omega⟩

theorem arrange (g : Net) (d : Block → Nat) (L : Blocks) :
    ∃ T : Blocks, T.Perm L ∧ Ordered g d T := by
  suffices ∀ n, ∀ l : Blocks, l.length = n → ∀ f, ∃ t, t.Perm l ∧ Ordered g f t from
    this _ _ rfl d
  intro n
  induction n with
  | zero =>
    intro l hl f; rw [List.eq_nil_of_length_eq_zero hl]
    exact ⟨[],.refl _,fun _ _ _ h => by contradiction,fun _ _ _ _ _ h => by contradiction⟩
  | succ n ih =>
    intro l hl f
    obtain ⟨x,hx,first⟩ := firstBlock l f (by intro eq; simp [eq] at hl)
    let u := l.erase x
    let m := sum u (link g x)
    let next := fun j => f j * (m+1) + (m - link g x j)
    have p : (x::u).Perm l := (List.perm_cons_erase hx).symm
    have len := p.length_eq
    rw [List.length_cons] at len
    obtain ⟨t,pt,k⟩ := ih u (by omega) next
    have z (i) (hi : i < t.length) : link g x (atB t i) ≤ m := single_term (pt.subset (at_mem hi)) _
    refine ⟨x::t,(pt.cons _).trans p,?_,?_⟩
    · intro i j ij hj
      cases i with
      | zero => exact first _ (p.subset ((pt.cons _).subset (at_mem hj)))
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [at_tail,List.length_cons] at hj ⊢
          have e := k.sorted i j (by omega) (by omega)
          unfold next at e
          apply Nat.le_of_not_gt
          intro neg
          have a := Nat.mul_le_mul_right (m+1) neg
          rw [Nat.succ_mul] at a
          omega
    · intro i a b ia ab hb eq prev
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [at_tail,List.length_cons] at eq hb prev ⊢
          cases i with
          | zero =>
            have h := k.sorted a b (by omega) (by omega)
            simp only [next,eq] at h
            have := z a (by omega); have := z b (by omega)
            rw [at_head]; omega
          | succ i =>
            have e := prev 0 (by omega)
            rw [at_tail]
            apply k.ties i a b (by omega) (by omega) (by omega)
            · simp only [at_head] at e; simp only [next,eq,e]
            · intro j hj; exact prev (j+1) (by omega)

end Bound.Short
#print axioms Bound.Short.arrange
