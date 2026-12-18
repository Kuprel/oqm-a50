import Bound.Seven
import Bound.Density

namespace Bound
open Golay
variable {g : Net}

/-- A crossing of the two differences loses two cut edges and at most
two units of coverage. This estimate also applies to multigraphs. -/
theorem cross_count (c : Core g) (f t : Paint) :
    touch g (cap f t) + touch g (cup f t) ≤ touch g f + touch g t ∧
    touch g f + touch g t + cut g (cap f t) + cut g (cup f t) ≤
      touch g (cap f t) + touch g (cup f t) + cut g f + cut g t := by
  have aux (l : Net) (h : ∀ e ∈ l, e.w ≤ 2) :
      touch l (cap f t) + touch l (cup f t) ≤ touch l f + touch l t ∧
      touch l f + touch l t + cut l (cap f t) + cut l (cup f t) ≤
        touch l (cap f t) + touch l (cup f t) + cut l f + cut l t := by
    induction l with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons e l ih =>
      obtain ⟨a,b⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      have k := h _ List.mem_cons_self
      simp only [touch_cons,cut_cons]
      generalize touch l (cap f t) = n at *
      generalize touch l (cup f t) = r at *
      generalize cut l (cap f t) = u at *
      generalize cut l (cup f t) = v at *
      unfold cap cup diff
      cases f e.u <;> cases f e.v <;> cases t e.u <;> cases t e.v <;> simp <;> omega
  exact aux g c.maxW

theorem monotone_touch (g : Net) {f t : Paint}
    (h : ∀ x, f x = true → t x = true) : touch g f ≤ touch g t := by
  apply sum_le
  intro e _
  split
  · rename_i k
    have m : (t e.u || t e.v) = true := by
      rw [Bool.or_eq_true] at k ⊢
      exact k.imp (h _) (h _)
    rw [if_pos m]; exact Nat.le_refl _
  · exact Nat.zero_le _

theorem touch7 (c : Core g) (r : Rigid g []) (f : Paint)
    (h : touch g f ≤ 7) : min (touch g f) 6 ≤ cut g f := by
  by_cases w : touch g f = 7
  · have k := r.1 f (by simpa [covered] using w)
    omega
  · have le : inside g f ≤ touch g f := by
      apply sum_le
      intro e _
      cases f e.u <;> cases f e.v <;> simp
    have k := c.safe f (by simp only [sum_nil]; omega)
    simp only [sum_nil,Nat.zero_add] at k
    exact k

theorem common7 (c : Core g) (r : Rigid g []) {f t : Paint}
    (a : touch g f = 7) (b : touch g t = 7) (d : cut g f = 6) (e : cut g t = 6)
    (h : 4 ≤ touch g (cap f t)) :
    touch g (cap f t) = 7 ∧ cut g (cap f t) = 6 := by
  have ⟨s,w⟩ := cross_count c f t
  have k := r.2 f t
  simp only [covered,sum_nil,Nat.zero_add] at k
  have same := k a b (by omega) (by omega) (by omega)
  have big := touch7 c r (cup f t) (by omega)
  have small := touch7 c r (cap f t) (by omega)
  omega

theorem short_list {l : List V} (c : Core g) (nd : l.Nodup)
    (tc : touch g (sel l) = 7) (cc : cut g (sel l) = 6) : 4 ≤ l.length := by
  obtain ⟨a,b,bc,bd⟩ := balances c.maxW nd
  have j (v : V) : load g v ≤ deg g v := by
    rcases c.cubic v with d|d
    · have le : load g v ≤ 2 * deg g v := by
        have aux (l : Net) (h : ∀ e ∈ l, e.w ≤ 2) : load l v ≤ 2 * deg l v := by
          induction l with
          | nil => exact Nat.le_refl _
          | cons e l ih =>
            have a := Nat.mul_le_mul_left (hit v e.u + hit v e.v) (h e List.mem_cons_self)
            specialize ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
            rw [load_cons,deg_cons]; omega
        exact aux g c.maxW
      omega
    · have := single_le c v; omega
  have le : sum l (load g) ≤ sum l (deg g) := sum_le fun v _ => j v
  have sz : ∃ k, k ≤ l.length ∧ sum l (deg g) = 3*k := by
    clear a b bc bd le tc cc nd
    induction l with
    | nil => exact ⟨0,Nat.le_refl _,rfl⟩
    | cons v l ih =>
      obtain ⟨k,h,eq⟩ := ih
      rw [sum_cons,List.length_cons,eq]
      rcases c.cubic v with d|d
      · exact ⟨k,by omega,by omega⟩
      · exact ⟨k+1,by omega,by omega⟩
  obtain ⟨k,_,_⟩ := sz
  omega

/-- Two four-vertex sets isolating seven outputs cannot share four
attachments unless they include exactly the same vertices. -/
theorem force_common (c : Core g) (r : Rigid g []) {l u : List V}
    (nd : l.Nodup) (sz : l.length = 4)
    (a : touch g (sel l) = 7) (b : touch g (sel u) = 7)
    (d : cut g (sel l) = 6) (e : cut g (sel u) = 6)
    (h : 4 ≤ touch g (cap (sel l) (sel u))) : l ⊆ u := by
  obtain ⟨tx,cx⟩ := common7 c r a b d e h
  have eq : cap (sel l) (sel u) = sel (l.filter (sel u)) := by
    funext i; simp [cap,sel]
  rw [eq] at tx cx
  have bd := short_list c (nd.sublist List.filter_sublist) tx cx
  have q : l.filter (sel u) = l :=
    List.Sublist.eq_of_length List.filter_sublist (by have := List.length_filter_le (sel u) l;omega)
  intro x hx
  exact of_decide_eq_true (List.filter_eq_self.mp q _ hx)

end Bound
