import lower37.Blocks
import lower37.Check

/-! Counting the two orientations of each unit edge treats parallel edges
and loops uniformly. All formulas are additive on lists of vertices. -/
namespace Bound.Short
variable {g : Net} {l u v : Block}
def hits (u : Block) (z : V) := sum u (fun x => hit x z)
def link (g : Net) (u v : Block) :=
  sum (ones g) (fun e => hits u e.u * hits v e.v + hits u e.v * hits v e.u)
def degree (g : Net) (u : Block) := sum u (deg (ones g))

theorem links (g : Net) (u v : Block) : link g u v = link g v u := by
  apply sum_eq; intro e _; ac_rfl
theorem link_add (g : Net) (u v w : Block) :
    link g (u++v) w = link g u w + link g v w := by
  unfold link; rw [← linear]; apply sum_eq; intro e _
  simp only [hits,app,Nat.add_mul]; omega
theorem link_app (g : Net) (u v w : Block) :
    link g u (v++w) = link g u v + link g u w := by
  rw [links,link_add,links g v,links g w]
@[simp] theorem link_empty (g : Net) (u : Block) : link g [] u = 0 := by simp [link,hits,sum0]
@[simp] theorem link_nil (g : Net) (u : Block) : link g u [] = 0 := by rw [links,link_empty]

theorem degree_link (G : UnitGraph g l) (u : Block) : link g u l = degree g u := by
  suffices ∀ a : Net, a ⊆ g →
      sum a (fun e => hits u e.u * hits l e.v + hits u e.v * hits l e.u) = sum u (deg a)
    from this (ones g) (fun _ h => (List.mem_filter.mp h).1)
  intro a ha
  induction a with
  | nil => exact (sum0 u).symm
  | cons e a ih =>
    have z (v) (h : v ∈ l) : hits l v = 1 := by simp [hits,select_sum l G.nd,sel,h]
    have t := G.ends _ (ha List.mem_cons_self)
    have step : deg (e::a) = fun i => hit i e.u + hit i e.v + deg a i := funext (deg_cons _ _)
    rw [sum_cons,z _ t.1,z _ t.2,step,linear u,linear u,ih
      (fun _ h => ha (List.mem_cons_of_mem _ h)),Nat.mul_one,Nat.mul_one]; rfl

theorem degree_cons (g : Net) (x : V) (u : Block) :
    degree g (x::u) = deg (ones g) x + degree g u := sum_cons _ _ _
theorem deg_both (g : Net) (x : V) : deg g x = deg (zeros g) x + deg (ones g) x := by
  unfold deg; rw [← sum_perm (zero_perm g),app]

theorem amount_add (g : Net) (u : Block) :
    sum u (deg g) = sum u (deg (zeros g)) + degree g u := by
  unfold degree; rw [← linear]; exact sum_eq (fun x _ => deg_both g x)

theorem degree_total (G : UnitGraph g l) : degree g l = 46 := by
  rw [← degree_link G]
  have z (v) (h : v ∈ l) : hits l v = 1 := by simp [hits,select_sum l G.nd,sel,h]
  have w : mass (zeros g) = 0 := by
    rw [← sum0 (zeros g)]; apply sum_eq
    intro e he; simpa using (List.mem_filter.mp he).2
  have p := (samePerm (zero_perm g)).wt
  unfold mass at p
  unfold mass at w; rw [app,w,Nat.zero_add] at p
  rw [← show 2 * mass (ones g) = 46 by change mass (ones g) = mass g at p; rw [p,G.wt]]
  unfold mass; rw [← factor]; apply sum_eq
  intro e he
  obtain ⟨h,ne⟩ := List.mem_filter.mp he
  have ends := G.ends _ h
  have a : e.w = 1 := by have := G.units _ h; simp at ne; omega
  rw [z _ ends.1,z _ ends.2,a]

theorem balance (G : UnitGraph g l) (u : Block) (nd : u.Nodup) :
    link g u u = 2 * inside g (sel u) ∧
    degree g u = inside g (sel u) + touch g (sel u) ∧
    cut g (sel u) + inside g (sel u) = cut (zeros g) (sel u) + touch g (sel u) := by
  let f := sel u
  have iz : inside (zeros g) f = 0 ∧ touch (zeros g) f = 0 := by
    exact ⟨(no_marks (g:=zeros g) (fun _ he => by simpa using (List.mem_filter.mp he).2) f 0).2.1,
      (no_marks (g:=zeros g) (fun _ he => by simpa using (List.mem_filter.mp he).2) f 0).2.2.1⟩
  have a (e : Edge) (he : e ∈ ones g) : e.w = 1 := by
    obtain ⟨h,ne⟩ := List.mem_filter.mp he; have := G.units _ h; simp at ne; omega
  have eq : inside (ones g) f = inner (ones g) f := by
    apply sum_eq; intro e he; rw [a _ he]
  have b := balances (g:=ones g) (fun e he => by rw [a _ he]; decide) nd
  have le : link g u u = 2 * inner (ones g) f := by
    unfold inner
    rw [← factor]; apply sum_eq; intro e _
    simp only [f,hits,select_sum _ nd]
    exact (show ∀ a b : Bool, a.toNat*b.toNat + b.toNat*a.toNat = 2*(if a && b then 1 else 0) by decide) _ _
  obtain ⟨cd,wt,_⟩ := b
  change degree g u = cut (ones g) f + 2 * inner (ones g) f at cd
  have eq' : Bound.load (ones g) = deg (ones g) := by
    funext x; apply sum_eq; intro e he; rw [a _ he,Nat.mul_one]
  rw [eq'] at wt
  change degree g u = inside (ones g) f + touch (ones g) f at wt
  have h := samePerm (zero_perm g)
  rw [← h.i,← h.t,← h.c]
  change _ = 2 * inside _ f ∧ _ = inside _ f + touch _ f ∧
    cut _ f + inside _ f = cut _ f + touch _ f
  have ci : inside (zeros g ++ ones g) f = inside (zeros g) f + inside (ones g) f := app _ _ _
  have ct : touch (zeros g ++ ones g) f = touch (zeros g) f + touch (ones g) f := app _ _ _
  have cc : cut (zeros g ++ ones g) f = cut (zeros g) f + cut (ones g) f := app _ _ _
  omega

/-- It suffices to have a lower bound on twice the number of internal edges,
and upper bounds on the volume and number of cut zero edges. -/
theorem inequality (G : UnitGraph g l) (u : Block) (nd : u.Nodup) (v k e : Nat)
    (lim : v ≤ 23) (kc : k ≤ 2) (n : cut (zeros g) (sel u) ≤ k)
    (vol : degree g u + cut (zeros g) (sel u) ≤ v) (ed : e ≤ link g u u) :
    (k = 0 → 0 < e → 8 ≤ v) ∧ (2*(k+2) ≤ e → e+9 ≤ v) := by
  have := G.cuts (sel u)
  have := balance G u nd
  omega

end Bound.Short
#print axioms Bound.Short.inequality
