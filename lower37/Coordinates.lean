import lower37.Board
namespace Bound.Short
open Check
variable {g : Net} {l : Block} {u p : Slots} {ex : Nat → Nat}

theorem link_perm (g : Net) (z : Block) {a b : Block} (k : a.Perm b) :
    link g a z = link g b z := by
  have h (v) : hits a v = hits b v := sum_perm k _
  simp only [link,h]

theorem link_collect (g : Net) (u : Slots) (s : List Nat) (z : Block) :
    link g (collect u s) z = sum s (fun i => link g (u i) z) := by
  induction s with
  | nil => exact link_empty _ _
  | cons i s ih => rw [show collect u (i::s) = u i ++ collect u s by simp [collect],
      link_add,ih,sum_cons]
theorem collect_link (g : Net) (z : Block) (u : Slots) (s : List Nat) :
    link g z (collect u s) = sum s (fun j => link g z (u j)) := by
  rw [links,link_collect]; exact sum_eq (fun _ _ => links _ _ _)

theorem Board.row (B : Board g l u p ex) (w : Block) :
    sum ten (fun j => link g w (u j)) = degree g w := by
  rw [← collect_link,links,link_perm _ _ B.whole,links,degree_link B.G]

theorem Board.total (B : Board g l u p ex) :
    sum ten (fun i => degree g (u i)) = 46 := by
  unfold degree
  rw [← collect_sum,sum_perm B.whole]
  exact degree_total B.G

theorem Board.nd (B : Board g l u p ex) {i} (hi : i < 10) : (u i).Nodup := by
  simpa [collect] using nodup_collect (s:=[i]) (B.whole.nodup_iff.mpr B.G.nd) (by simp) (by simp [hi])

theorem Board.sub (B : Board g l u p ex) {i} (hi : i < 10) : u i ⊆ l :=
  fun _ hx => B.whole.subset (in_collect (inTen hi) hx)

theorem Board.pair (B : Board g l u p ex) {i} (hi : i < 10) (w : Block) :
    link g (p (2*i)) w + link g (p (2*i+1)) w ≤ link g (u i) w := by
  obtain ⟨r,pr⟩ := (B.offer i hi).subset
  rw [← link_perm g w pr,link_add,link_add]; omega

theorem Board.part (B : Board g l u p ex) {i} (hi : i < 20) :
    p i ⊆ u (i/2) ∧ (p i).Nodup ∧
    sum (p i) (deg (zeros g)) ≤ 1 ∧ sum (p i) (deg g) ≤ 3 ∧
    (4 ≤ degree g (u (i/2)) → ex (i/2) = 0 → degree g (p i) = 2) := by
  have h := B.offer (i/2) (by omega)
  obtain ⟨r,pr⟩ := h.subset
  have k := List.nodup_append.mp
    (List.nodup_append.mp (pr.nodup_iff.mpr (B.nd (by omega)))).1
  rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with a|a
  · refine ⟨?_,a.symm ▸ k.1,?_,?_,fun x y => ?_⟩
    · intro z hz; rw [a] at hz; exact pr.subset (by simp [hz])
    · rw [a]; exact h.first.1
    · rw [a]; exact h.first.2
    · rw [a]; exact (h.high x y).1
  · refine ⟨?_,a.symm ▸ k.2.1,?_,?_,fun x y => ?_⟩
    · intro z hz; rw [a] at hz; exact pr.subset (by simp [hz])
    · rw [a]; exact h.second.1
    · rw [a]; exact h.second.2
    · rw [a]; exact (h.high x y).2

structure Coordinates (g : Net) (u p : Slots) (ex : Nat → Nat) (x : Values) : Prop where
  cap : ∀ i, x i ≤ 63
  d : ∀ i, i < 10 → x i = degree g (u i)
  a : ∀ i j, i < 10 → j < 10 → ends x i j = link g (u i) (u j)
  c : ∀ i j, i < 20 → j < 10 → port x i j = link g (p i) (u j)
  z : ∀ i, i < 10 → exempt x i = ex i

def edgeVal (g : Net) (u : Slots) (i j : Nat) :=
  if i = j then link g (u i) (u i) / 2 else link g (u i) (u j)

def encode (g : Net) (u p : Slots) (ex : Nat → Nat) (v : Nat) :=
  min 63 (if v < 10 then degree g (u v)
    else if v < 110 then edgeVal g u ((v-10)/10) ((v-10)%10)
    else if v < 310 then link g (p ((v-110)/10)) (u ((v-110)%10))
    else ex (v-310))

theorem coordinates (B : Board g l u p ex) : Coordinates g u p ex (encode g u p ex) := by
  have d (i) (hi : i < 10) : degree g (u i) ≤ 46 := by
    rw [← B.total]; exact single_term (inTen hi) (fun x => degree g (u x))
  have a (w : Block) (j) (hj : j < 10) : link g w (u j) ≤ degree g w := by
    rw [← B.row]; exact single_term (inTen hj) (fun x => link g w (u x))
  refine ⟨fun _ => Nat.min_le_left _ _,?_,?_,?_,?_⟩
  · intro i hi; have := d i hi
    rw [encode,if_pos hi,Nat.min_eq_right (by omega)]
  · intro i j hi hj
    have eq : adj (encode g u p ex) i j = min 63 (edgeVal g u (min i j) (max i j)) := by
      unfold adj encode
      rw [if_neg (by omega),if_pos (by omega)]
      have r : 10 + 10*min i j + max i j - 10 = 10*min i j + max i j := by omega
      rw [r,show (10*min i j + max i j)/10 = min i j by omega,
        show (10*min i j + max i j)%10 = max i j by omega]
    have t := a (u i) j hj
    have := d i hi
    rw [ends,eq]
    by_cases h : i = j
    · subst j
      have ev := (balance B.G (u i) (B.nd hi)).1
      simp only [if_true,Nat.min_self,Nat.max_self,edgeVal]; omega
    rw [if_neg h]
    by_cases ij : i ≤ j
    · rw [Nat.min_eq_left ij,Nat.max_eq_right ij,edgeVal,if_neg h,Nat.min_eq_right (by omega)]
    · have ji : j ≤ i := by omega
      rw [Nat.min_eq_right ji,Nat.max_eq_left ji,edgeVal,if_neg (Ne.symm h),links g (u j),
        Nat.min_eq_right (by omega)]
  · intro i j hi hj
    have t := a (p i) j hj
    have := (B.part hi).2.2.2.1
    have := amount_add g (p i)
    unfold port encode
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (110+10*i+j-110)/10 = i by omega,show (110+10*i+j-110)%10 = j by omega,
      Nat.min_eq_right (by omega)]
  · intro i hi
    have := B.special i
    unfold exempt encode
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),show 310+i-310 = i by omega,
      Nat.min_eq_right (by omega)]

end Bound.Short
#print axioms Bound.Short.coordinates
