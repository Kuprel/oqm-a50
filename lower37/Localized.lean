import Bound.Charge

/-! The charge estimate for an arbitrary part of the cubic core.
This file does not import any numerical result from the enumeration. -/
namespace Bound
namespace Localized
variable {g : Net}

theorem transfer_bound (w d y : Nat) (i j : Bool) :
    transfer w d y i j ≤ 8 := by
  unfold transfer
  (repeat' split) <;> cases i <;> cases j <;> decide

theorem transfer_small (w d y : Nat) (i j : Bool) (h : w = 0 → d ≠ 3) :
    transfer w d y i j ≤ 5 := by
  unfold transfer
  (repeat' split) <;> first | omega | (cases i <;> cases j <;> decide)

noncomputable def part (f : Paint) (k : V → Port → Nat) (x : V) (p : Port) :=
  if f x then k x p else 0

def ends (k : V → Port → Nat) (e : Edge) :=
  k e.u (e.v,e.w) + k e.v (e.u,e.w)

def count (f : Paint) (e : Edge) := (f e.u).toNat + (f e.v).toNat

noncomputable def sent (g : Net) (x : V) (p : Port) :=
  transfer p.2 (load g x) (load g p.1) (flag g p.1 (x,p.2)) (flag g x p)

/-- Only transfers coming out of the selected side need an upper bound. -/
theorem edge_budget (f : Paint) (b m : Nat)
    (e : Edge) (hu' : (e.v,e.w) ∈ ports g e.u) (hv' : (e.u,e.w) ∈ ports g e.v)
    (limit : ∀ x (p : Port), p ∈ ports g x → f x = true → f p.1 = false →
      sent g x p + m*p.2 ≤ b) :
    ends (part f (give g)) e + 22 * (if f e.u && f e.v then e.w else 0) +
      (11+m) * (if f e.u || f e.v then e.w else 0) ≤
    ends (part f (receive g)) e + (11+m) * (if f e.u && f e.v then e.w else 0) + 7 * count f e + b * diff (f e.u) (f e.v) := by
  cases hu : f e.u <;> cases hv : f e.v
  · simp [ends,part,count,hu,hv,diff]
  · have h := limit e.v (e.u,e.w) hv' hv hu
    simp [sent] at h
    simp [ends,part,count,hu,hv,diff,give,receive,Nat.add_mul]
    omega
  · have h := limit e.u (e.v,e.w) hu' hu hv
    simp [sent] at h
    simp [ends,part,count,hu,hv,diff,give,receive,Nat.add_mul]
    omega
  · simp [ends,part,count,hu,hv,diff,give,receive,Nat.add_mul]
    omega

theorem budget (c : Core g) (r : Rigid g []) (l : List V) (nd : l.Nodup)
    (all : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l)
    (f : Paint) (b m : Nat)
    (limit : ∀ x (p : Port), p ∈ ports g x → f x = true → f p.1 = false →
      sent g x p + m*p.2 ≤ b) :
    22 * inside g f + (11+m)*touch g f ≤
      (11+m)*inside g f + 21 * sum l (fun x => (f x).toNat) + b * cut g f := by
  let s := part f (give g)
  let t := part f (receive g)
  have localLimit (x : V) :
      sum (ports g x) (t x) ≤ sum (ports g x) (s x) := by
    have h := local_charge c r x
    change sum _ (fun p => if f x then receive g x p else 0) ≤
      sum _ (fun p => if f x then give g x p else 0)
    cases hx : f x <;> simp [h]
  have inequality := sum_le (l:=l) (fun x _ => localLimit x)
  rw [exchange l g t nd all, exchange l g s nd all] at inequality
  change sum g (ends t) ≤ sum g (ends s) at inequality
  have internal (z : Net) (sub : z ⊆ g) :
      sum z (ends s) + 22 * inside z f + (11+m)*touch z f ≤
      sum z (ends t) + (11+m)*inside z f + 7 * sum z (count f) + b * cut z f := by
    induction z with
    | nil => simp [inside,cut,touch]
    | cons e z ih =>
      have he := sub List.mem_cons_self
      have he' : (e.v,e.w) ∈ ports g e.u := by
        apply List.mem_flatMap.mpr
        exact ⟨e,he,by simp⟩
      have he'' : (e.u,e.w) ∈ ports g e.v := by
        apply List.mem_flatMap.mpr
        exact ⟨e,he,by simp⟩
      have step := edge_budget (g:=g) f b m e he' he'' limit
      specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [sum_cons,inside_cons,touch_cons,cut_cons,Nat.mul_add]
      change ends s e + _ + _ ≤ ends t e + _ + _ + _ at step
      omega
  have edges := internal g (fun _ h => h)
  have incidence : sum g (count f) ≤ 3 * sum l (fun x => (f x).toNat) := by
    let v (x : V) (_ : Port) := (f x).toNat
    change sum g (fun e => v e.u (e.v,e.w) + v e.v (e.u,e.w)) ≤ _
    rw [← exchange l g v nd all]
    have le (x : V) : sum (ports g x) (v x) ≤ 3 * (f x).toNat := by
      have eq (q : List Port) : sum q (v x) = q.length * (f x).toNat := by
        induction q with
        | nil => simp
        | cons a q ih => rw [sum_cons,ih,List.length_cons,Nat.add_mul]; simp [v,Nat.add_comm]
      rw [eq,port_deg]
      exact Nat.mul_le_mul_right _ (c.le x)
    have h := sum_le (l:=l) (fun x _ => le x)
    have eq (q : List V) :
        sum q (fun x => 3 * (f x).toNat) = 3 * sum q (fun x => (f x).toNat) := by
      induction q with
      | nil => simp
      | cons x q ih => rw [sum_cons,sum_cons,ih,Nat.mul_add]
    rw [eq] at h
    exact h
  omega

theorem inside_le (c : Core g) (r : Rigid g []) (l : List V) (nd : l.Nodup)
    (all : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l) (f : Paint) :
    22 * inside g f ≤ 21 * sum l (fun x => (f x).toNat) + 8 * cut g f :=
  by
    have h := budget c r l nd all f 8 0 (fun x p _ _ _ => by
      simpa [sent] using transfer_bound p.2 (load g x) (load g p.1) (flag g p.1 (x,p.2)) (flag g x p))
    have le : inside g f ≤ touch g f := by
      apply sum_le; intro e _
      cases f e.u <;> cases f e.v <;> simp
    omega

theorem weighted (c : Core g) (r : Rigid g []) (l : List V) (nd : l.Nodup)
    (all : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l) (f : Paint) :
    7 * inside g f + 15 * touch g f ≤
      21 * sum l (fun x => (f x).toNat) + 8 * cut g f := by
  have h := budget c r l nd all f 8 4 (by
    intro x p hp _ _
    have le := (facts c hp).1
    unfold sent transfer
    (repeat' split) <;> first | omega | (generalize flag _ _ _ = i; cases i <;> simp <;> omega))
  omega

theorem inside_five (c : Core g) (r : Rigid g []) (l : List V) (nd : l.Nodup)
    (all : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l) (f : Paint)
    (noThree : ∀ x (p : Port), p ∈ ports g x → f x = true → f p.1 = false →
      p.2 = 0 → load g x ≠ 3) :
    22 * inside g f ≤ 21 * sum l (fun x => (f x).toNat) + 5 * cut g f :=
  by
    have h := budget c r l nd all f 5 0 (by
      intro x p hp a b
      simp only [Nat.zero_mul,Nat.add_zero,sent]
      exact transfer_small _ _ _ _ _ (noThree x p hp a b))
    have le : inside g f ≤ touch g f := by
      apply sum_le; intro e _
      cases f e.u <;> cases f e.v <;> simp
    omega

set_option maxHeartbeats 40000000 in
/-- For equality at a vertex sending five across a zero-weight port,
the other two weights must both be one. The gains on the other two
ports are b and z. The gain across the first port is a. -/
theorem tight_five :
    ∀ q' r' : Fin 3, ∀ a' b' z' : Fin 4, ∀ i j k : Bool,
    let q := q'.val
    let r := r'.val
    let a := a'.val
    let b := b'.val
    let z := z'.val
    let d := q+r
    d ≤ 3 → d+b ≤ 4 → d+z ≤ 4 →
    transfer 0 d a (other b z) i = 5 →
    11*d + transfer 0 a d i (other b z) + transfer q (b+q) d j (other z a) +
      transfer r (z+r) d k (other a b) =
    21 + transfer 0 d a (other b z) i + transfer q d (b+q) (other z a) j +
      transfer r d (z+r) (other a b) k →
    q = 1 ∧ r = 1 := by
  decide +kernel

end Localized
end Bound
#print axioms Bound.Localized.inside_le
#print axioms Bound.Localized.inside_five
#print axioms Bound.Localized.tight_five
