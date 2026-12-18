import Bound.Overlap

/-! Small induced stars and paths in the weighted cubic core. -/
namespace Bound
variable {g : Net} {x : V} {a b z m n : Port}

def High (g : Net) (x : V) (p : Port) : Prop :=
  ∃ u v : Port, (ports g p.1).Perm [(x,p.2),u,v] ∧ 2 ≤ gain g u

theorem rotate (h : (ports g x).Perm [a,b,z]) : (ports g x).Perm [b,z,a] :=
  h.trans (List.perm_append_comm (l₁:=[a]) (l₂:=[b,z]))

theorem swapLast (h : (ports g x).Perm [a,b,z]) : (ports g x).Perm [a,z,b] :=
  h.trans ((List.Perm.swap _ _ _).cons _)

theorem weights (h : (ports g x).Perm [a,b,z]) :
    load g x = a.2 + b.2 + z.2 := by
  rw [← port_load,sum_perm h]; simp [Nat.add_assoc]

theorem noLoop_of_high_gain (c : Core g) (p : a ∈ ports g x) (big : 2 ≤ gain g a) : x ≠ a.1 := by
  intro eq
  have := loop_budget c p eq
  unfold gain at big; rw [← eq] at big; omega

def cost (g : Net) (k : Nat → Nat) (f : Paint) :=
  sum g (fun e => if f e.u && f e.v then k e.w else 0)

theorem addLoop (p : b ∈ ports g x) (eq : x = b.1)
    (k : Nat → Nat) (f : Paint) (on : f x = true) :
    sum (ports g x) (benefit k f x) + k b.2 ≤ cost g k f := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp p
  have hp : e.u = x ∧ e.v = x ∧ e.w = b.2 := by
    rcases List.mem_append.mp h with h'|h' <;> split at h' <;> simp at h' <;>
      subst b <;> simp_all
  have bd := port_bonus (g.erase e) k f x on
  rw [ports_add] at bd
  unfold cost
  rw [ports_add,sum_perm (List.perm_cons_erase he),sum_perm (List.perm_cons_erase he)
    (fun t => if f t.u && f t.v then k t.w else 0),sum_cons,sum_cons]
  simp only [hp.1,hp.2.1,hp.2.2,on,Bool.and_self,if_true]
  have zero : benefit k f x (x,b.2) = 0 := by simp [benefit]
  rw [zero]; omega

def later (k : Nat → Nat) (f : Paint) (x y : V) (p : Port) :=
  if x ≠ p.1 ∧ y ≠ p.1 ∧ f p.1 then k p.2 else 0

/-- Count edges at x first. At y skip those already counted at x. -/
theorem pairBonus (g : Net) (k : Nat → Nat) (f : Paint) (x y : V)
    (h : x ≠ y) (hx : f x = true) (hy : f y = true) :
    sum (ports g x) (benefit k f x) + sum (ports g y) (later k f x y) ≤
    cost g k f := by
  rw [ports_add,ports_add]
  have linear (l : Net) (p q : Edge → Nat) :
      sum l p + sum l q = sum l (fun a => p a + q a) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [sum_cons,sum_cons,sum_cons,← ih]; omega
  rw [linear]
  apply sum_le; intro e _
  generalize e.u = u; generalize e.v = v
  by_cases xu : x = u <;> by_cases xv : x = v <;>
    by_cases yu : y = u <;> by_cases yv : y = v <;>
      simp_all [hit,benefit,later]

theorem initialCost (h : (ports g x).Perm [a,b,z]) (ea : x ≠ a.1)
    (k : Nat → Nat) {f : Paint} (hx : f x = true) (ha : f a.1 = true) (hb : f b.1 = true) :
    k a.2 + k b.2 ≤ cost g k f := by
  by_cases eb : x = b.1
  · have p := addLoop (h.mem_iff.mpr (by simp)) eb k f hx
    rw [sum_perm h,sum_cons] at p
    rw [show benefit k f x a = k a.2 by simp [benefit,ha,ea]] at p
    omega
  · have p := port_bonus g k f x hx
    rw [sum_perm h,sum_cons,sum_cons] at p
    rw [show benefit k f x a = k a.2 by simp [benefit,ha,ea],
      show benefit k f x b = k b.2 by simp [benefit,hb,eb]] at p
    unfold cost; omega

theorem initialDistinct (c : Core g) (h : (ports g x).Perm [a,b,z])
    (ea : x ≠ a.1) (ag : gain g a = 2) (low : b.2 < load g x) :
    [x,a.1,b.1].Nodup := by
  have ne : b.1 ∉ [x,a.1] := by
    intro bad
    have k (w : Nat → Nat) := initialCost h ea w (f:=sel [x,a.1])
      (by simp [sel]) (by simp [sel]) (by simp [sel,bad])
    have j : 1+1 ≤ inner g (sel [x,a.1]) := k (fun _ => 1)
    have m : 2-a.2+(2-b.2) ≤ twice g (sel [x,a.1]) := k (fun i => 2-i)
    have dx := c.le x
    have da := c.le a.1
    have rx := single_le c x
    have ra := single_le c a.1
    have t := budget c (l:=[x,a.1]) (by simp [ea]) (by simp;omega)
      (by simp only [sum_cons,sum_nil];omega)
    simp only [sum_cons,sum_nil] at t
    unfold gain at ag; omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp [ea,Ne.symm ne.1,Ne.symm ne.2]

end Bound
