import Bound.Basic

namespace Bound
structure Core (g : Net) : Prop where
  maxW : ∀ e ∈ g, e.w ≤ 2
  cubic : ∀ x, deg g x = 0 ∨ deg g x = 3
  safe : Safe g []

abbrev Port := V × Nat

def ports (g : Net) (x : V) : List Port :=
  g.flatMap fun e => (if x = e.u then [(e.v,e.w)] else []) ++
    (if x = e.v then [(e.u,e.w)] else [])

theorem ports_add (g : Net) (x : V) (k : Port → Nat) :
    sum (ports g x) k = sum g (fun e =>
      hit x e.u * k (e.v,e.w) + hit x e.v * k (e.u,e.w)) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have step : ports (e::g) x =
        ((if x = e.u then [(e.v,e.w)] else []) ++
        (if x = e.v then [(e.u,e.w)] else [])) ++ ports g x := rfl
    rw [step,sum_cons]
    by_cases a : x = e.u
    · rw [if_pos a, show hit x e.u = 1 by rw [a,hit_self]]
      by_cases b : x = e.v
      · rw [if_pos b, show hit x e.v = 1 by rw [b,hit_self]]
        simp [ih,Nat.add_assoc]
      · rw [if_neg b,hit_ne b]
        simp [ih]
    · rw [if_neg a,hit_ne a]
      by_cases b : x = e.v
      · rw [if_pos b,show hit x e.v = 1 by rw [b,hit_self]]
        simp [ih]
      · rw [if_neg b,hit_ne b]
        simp [ih]

theorem port_deg (g : Net) (x : V) : (ports g x).length = deg g x := by
  have aux (l : List Port) : sum l (fun _ => 1) = l.length := by
    induction l <;> simp_all [Nat.add_comm]
  rw [← aux,ports_add]
  simp [deg]
theorem port_load (g : Net) (x : V) : sum (ports g x) Prod.snd = load g x := by
  rw [ports_add]; simp [load,Nat.add_mul]

theorem port_ends {g : Net} {x : V} {p : Port} (h : p ∈ ports g x) :
    0 < deg g p.1 ∧ ∃ e ∈ g, e.w = p.2 := by
  obtain ⟨e,he,he'⟩ := List.mem_flatMap.mp h
  have := ends_pos he
  rcases List.mem_append.mp he' with h'|h' <;> split at h' <;> simp at h' <;>
    subst p <;> exact ⟨by simp [this],e,he,rfl⟩

def sel (l : List V) : Paint := fun z => decide (z ∈ l)
def inner (g : Net) (f : Paint) := sum g fun e => if f e.u && f e.v then 1 else 0
def twice (g : Net) (f : Paint) := sum g fun e => if f e.u && f e.v then 2-e.w else 0

theorem select_sum (l : List V) (nd : l.Nodup) (z : V) :
    sum l (fun x => hit x z) = (sel l z).toNat := by
  induction l with
  | nil => simp [sel]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    rw [sum_cons,ih hl]
    by_cases eq : a = z
    · subst a; simp [sel,ha]
    · simp [sel,hit_ne eq,Ne.symm eq]

theorem sum_distrib (l : List V) (p q : V → Nat) (c : Nat) :
    sum l (fun x => (p x+q x)*c) = (sum l p + sum l q)*c := by
  induction l with
  | nil => simp
  | cons a l ih => rw [sum_cons,sum_cons,sum_cons,ih,← Nat.add_mul]; congr 1; omega

theorem sum_linear (l : List V) (p q : V → Nat) :
    sum l (fun x => p x + q x) = sum l p + sum l q := by
  simpa using sum_distrib l p q 1

theorem balances {g : Net} (mw : ∀ e ∈ g, e.w ≤ 2) {l : List V} (nd : l.Nodup) :
    sum l (deg g) = cut g (sel l) + 2 * inner g (sel l) ∧
    sum l (load g) = inside g (sel l) + touch g (sel l) ∧
    inside g (sel l) + twice g (sel l) = 2 * inner g (sel l) ∧
    inside g (sel l) ≤ touch g (sel l) := by
  induction g with
  | nil =>
    have z : ∀ t : List V, sum t (fun _ => 0) = 0 := by
      intro t; induction t <;> simp_all
    exact ⟨z l,z l,rfl,Nat.le_refl _⟩
  | cons e g ih =>
    obtain ⟨a,b,c,d⟩ := ih (fun i h => mw i (List.mem_cons_of_mem _ h))
    have w := mw e List.mem_cons_self
    have d1 : deg (e::g) = fun i => hit i e.u + hit i e.v + deg g i := funext fun _ => deg_cons _ _ _
    have d2 : load (e::g) = fun i => (hit i e.u + hit i e.v)*e.w + load g i :=
      funext fun _ => load_cons _ _ _
    rw [d1,d2,sum_linear,sum_linear _ (fun i => hit i e.u) (fun i => hit i e.v),
        sum_linear _ _ (load g),sum_distrib,select_sum l nd,select_sum l nd]
    unfold inner twice at *
    rw [cut_cons,inside_cons,touch_cons,sum_cons,sum_cons]
    cases sel l e.u <;> cases sel l e.v <;> simp [diff] at * <;> omega

def benefit (k : Nat → Nat) (f : Paint) (x : V) (p : Port) : Nat :=
  if x ≠ p.1 ∧ f p.1 then k p.2 else 0

theorem port_bonus (g : Net) (k : Nat → Nat) (f : Paint) (x : V) (on : f x = true) :
    sum (ports g x) (benefit k f x) ≤
      sum g (fun e => if f e.u && f e.v then k e.w else 0) := by
  rw [ports_add]
  apply sum_le
  intro e _
  by_cases a : x = e.u <;> by_cases b : x = e.v
  · simp [benefit,← a,← b]
  · simp [hit_ne b,← a,benefit,on,b]
  · simp [hit_ne a,← b,benefit,on,a]
  · simp [hit_ne a,hit_ne b]

theorem budget {g : Net} (c : Core g) {l : List V} (nd : l.Nodup)
    (_small : sum l (load g) ≤ 13)
    (_short : sum l (deg g) ≤ 5+2*inner g (sel l)) :
    sum l (load g) + twice g (sel l) ≤ sum l (deg g) := by
  obtain ⟨d,a,t,h⟩ := balances c.maxW nd
  have e := c.safe (sel l) (by simp only [sum_nil]; omega)
  simp only [sum_nil,Nat.zero_add] at e
  omega

theorem Core.le {g : Net} (c : Core g) (x : V) : deg g x ≤ 3 := by
  rcases c.cubic x with h|h <;> omega

theorem single {g : Net} (c : Core g) (x : V) :
    load g x + twice g (sel [x]) ≤ 3 := by
  have a : load g x ≤ 2 * deg g x := by
    unfold deg load
    have aux (l : List Edge) (h : ∀ e ∈ l, e.w ≤ 2) : load l x ≤ 2 * deg l x := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons e l ih =>
        have a := Nat.mul_le_mul_left (hit x e.u + hit x e.v) (h e List.mem_cons_self)
        specialize ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
        rw [load_cons,deg_cons]; omega
    exact aux g c.maxW
  have := c.le x
  have b := budget c (l:=[x]) (by simp) (by simp; omega) (by simp; omega)
  simp at b
  omega

theorem single_le {g : Net} (c : Core g) (x : V) : load g x ≤ 3 := by
  have := single c x; omega

end Bound
