import lower37.Small

/-! Layering vertex multiplicities replaces the unfolding into walks. -/
namespace Bound.Short
abbrev M := V → Nat
def points (w a b : Nat) := w * max a b + 2 * min a b
def score (g : Net) (m : M) := sum g (fun e => points e.w (m e.u) (m e.v))
def zeroM : M := fun _ => 0
def base (m : M) : Paint := fun v => decide (0 < m v)
def peel (m : M) : M := fun v => m v - 1

theorem layer (g : Net) (m : M) :
    score g m + cut g (base m) =
      score g (peel m) + touch g (base m) +
      sum g (fun e => (base m e.u).toNat + (base m e.v).toNat) := by
  unfold score touch cut
  rw [← linear,← linear,← linear]
  apply sum_eq; intro e _
  have step (a b w : Nat) :
      points w a b + diff (decide (0 < a)) (decide (0 < b)) =
      points w (a-1) (b-1) +
        (if decide (0 < a) || decide (0 < b) then w else 0) +
        ((decide (0 < a)).toNat + (decide (0 < b)).toNat) := by
    cases a <;> cases b <;> simp [points,diff,Nat.mul_succ,Nat.succ_max_succ,Nat.succ_min_succ] <;> omega
  exact step _ _ _

variable {g : Net} {l : List V}

theorem factor {α : Type} (u : List α) (m : Nat) (f : α → Nat) :
    sum u (fun x => m * f x) = m * sum u f := by
  induction u <;> simp_all [Nat.mul_add]

theorem count_ends (G : Graph g l) (f : M) :
    sum g (fun e => f e.u + f e.v) = 3 * sum l f := by
  have z := exchange l g (fun x _ => f x) G.nd G.ends
  rw [← z,← factor]
  apply sum_eq; intro x hx
  have h (t : List Port) : sum t (fun _ => f x) = t.length * f x := by
    induction t <;> simp_all [Nat.add_mul,Nat.add_comm]
  rw [h,port_deg,G.deg3 x hx]

theorem layered (G : Graph g l) (m : M) (sm : sum l m ≤ 6) :
    score g m ≤ 3 * sum l m + few (sum l m) := by
  suffices ∀ n, ∀ y : M, sum l y = n → n ≤ 6 → score g y ≤ 3*n + few n from this _ m rfl sm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y ne small
    have split : num l (base y) + sum l (peel y) = n := by
      rw [← ne]; unfold num; rw [← linear]; apply sum_eq; intro x _
      simp [base,peel]; cases y x <;> simp [Nat.add_comm]
    by_cases zero : num l (base y) = 0
    · have z (x) (h : x ∈ l) : y x = 0 := by
        have le := single_term h (fun j => (base y j).toNat)
        change (base y x).toNat ≤ num l (base y) at le
        rw [zero] at le; simp [base] at le; exact le
      have eq : score g y = 0 := by
        rw [← sum0 g]; apply sum_eq; intro e he
        simp [points,z _ (G.ends _ he).1,z _ (G.ends _ he).2]
      omega
    have k := layer g y
    rw [count_ends G (fun x => (base y x).toNat)] at k
    change score g y + _ = score g _ + _ + 3*num l (base y) at k
    have a := small_cut G (base y) (by omega)
    have b := ih (sum l (peel y)) (by omega) _ rfl (by omega)
    have c := few_add (a:=num l (base y)) (b:=sum l (peel y)) (by omega)
    rw [split] at c
    omega

def pooled (a b c : M) : M := fun i => a i + b i + c i
def rooted (a b c : M) (x : V) : M := fun i => pooled a b c i + hit i x
def token (m : M) (x : V) (p : Port) := if m x < m p.1 then 2 - p.2 else 0
def tokens (a b c : M) (x : V) (p : Port) :=
  if a x < a p.1 ∨ b x < b p.1 ∨ c x < c p.1 then 2 - p.2 else 0
def loops (x : V) (e : Edge) := if x = e.u ∧ x = e.v then 2 - e.w else 0

theorem combine (G : Graph g l) (a b c : M) (x : V) :
    score g a + score g b + score g c + load g x +
      sum (ports g x) (tokens a b c x) + sum g (loops x) ≤ score g (rooted a b c x) := by
  rw [ports_add]
  unfold score load
  simp only [← linear]
  apply sum_le
  intro e he
  have w := G.c.maxW e he
  have alt (i j : Nat) : points e.w i j = e.w * (i+j) + (2-e.w) * min i j := by
    rcases show e.w = 0 ∨ e.w = 1 ∨ e.w = 2 by omega with h|h|h <;>
      simp [points,h] <;> omega
  simp only [alt,rooted,pooled,tokens,loops]
  have hh (i : V) : hit i x = hit x i := by simp [hit,eq_comm]
  rw [hh e.u,hh e.v]
  by_cases hu : x = e.u <;> by_cases hv : x = e.v
  · rcases show e.w = 0 ∨ e.w = 1 ∨ e.w = 2 by omega with q|q|q <;>
      simp [← hu,← hv,q] <;> omega
  · simp only [hit_ne hv,hv,and_false,if_false,← hu]
    simp only [hit_self,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
    rcases show e.w = 0 ∨ e.w = 1 ∨ e.w = 2 by omega with q|q|q <;>
      rw [q] <;> split <;> omega
  · simp only [hit_ne hu,hu,false_and,if_false,← hv]
    simp only [hit_self,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero]
    rcases show e.w = 0 ∨ e.w = 1 ∨ e.w = 2 by omega with q|q|q <;>
      rw [q] <;> split <;> omega
  · simp only [hit_ne hu,hit_ne hv,hu,false_and,if_false,
      Nat.zero_mul,Nat.add_zero]
    rcases show e.w = 0 ∨ e.w = 1 ∨ e.w = 2 by omega with q|q|q <;> rw [q] <;> omega

theorem rooted_count (G : Graph g l) {x : V} (hx : x ∈ l) (a b c : M) :
    sum l (rooted a b c x) = sum l a + sum l b + sum l c + 1 := by
  have := select_sum l G.nd x
  unfold rooted pooled
  rw [linear,linear,linear,this]; simp [sel,hx]

theorem loop_pay {x : V} {p : Port} (h : p ∈ ports g x)
    (a b c : M) :
    2 - p.2 ≤ tokens a b c x p + sum g (loops x) +
      token (rooted a b c x) p.1 (x,p.2) := by
  by_cases z : x = p.1
  · obtain ⟨e,he,k⟩ := List.mem_flatMap.mp h
    have hp : e.u = x ∧ e.v = x ∧ e.w = p.2 := by
      rcases List.mem_append.mp k with w|w <;> split at w <;> simp at w <;>
        subst p <;> simp_all
    have t := single_term he (loops x)
    simp [loops,hp] at t; omega
  simp only [tokens,token,rooted,pooled,hit_self,hit_ne (Ne.symm z)]
  (repeat' split) <;> omega

def profit (g : Net) (l : List V) (x : V) (p : Port) (m : M) :=
  score g m + token m x p - 3*sum l m
structure Opt (g : Net) (l : List V) (x : V) (p : Port) (n v : Nat) : Prop where
  witness : ∃ m, sum l m ≤ n ∧ score g m + token m x p = v + 3*sum l m
  bound : ∀ m, sum l m ≤ n → score g m + token m x p ≤ v + 3*sum l m

theorem opt_exists (G : Graph g l) (x : V) (p : Port) (n : Nat) (s : n ≤ 5) :
    ∃ v, Opt g l x p n v := by
  have z : sum l zeroM = 0 := sum0 l
  obtain ⟨a,ha,top⟩ := best (fun m => sum l m ≤ n) (profit g l x p) 3
    ⟨zeroM,by omega⟩ (by
      intro m hm
      have := layered G m (by omega)
      unfold profit token few at *
      (repeat' split at *) <;> omega)
  refine ⟨profit g l x p a,?_,?_⟩
  · by_cases h : profit g l x p a = 0
    · refine ⟨zeroM,by omega,?_⟩
      have eq : score g zeroM = 0 := by
        rw [← sum0 g]; apply sum_eq; intro e _; simp [zeroM,points]
      simp [h,eq,z,token]; simp [zeroM]
    · refine ⟨a,ha,?_⟩; unfold profit at *; omega
  · intro m hm
    have := top m hm
    unfold profit at *; omega

noncomputable def val (G : Graph g l) (x : V) (p : Port) (n : Nat) :=
  Classical.choose (opt_exists G x p (min n 5) (Nat.min_le_right _ _))

theorem optimal (G : Graph g l) (x : V) (p : Port) {n : Nat} (s : n ≤ 5) :
    Opt g l x p n (val G x p n) := by
  have t := Classical.choose_spec (opt_exists G x p (min n 5) (Nat.min_le_right _ _))
  change Opt _ _ _ _ _ (val G x p n) at t
  rwa [Nat.min_eq_left s] at t

variable {x : V} {p q r : Port}
theorem val_bound (G : Graph g l) (h : p ∈ ports g x) {n : Nat} (s : n ≤ 5) :
    val G x p n + p.2 ≤ 2 + few n := by
  obtain ⟨m,hm,k⟩ := (optimal G x p s).witness
  have := layered G m (by omega)
  have := (facts G.c h).1
  unfold token at k; unfold few at *
  (repeat' split at *) <;> omega

theorem val_zero (G : Graph g l) (h : p ∈ ports g x) : val G x p 0 = 0 := by
  obtain ⟨m,hm,k⟩ := (optimal G x p (n:=0) (by decide)).witness
  have ht := layered G m (by omega)
  have hv : p.1 ∈ l := by
    obtain ⟨e,he,a⟩ := List.mem_flatMap.mp h
    have := G.ends _ he
    rcases List.mem_append.mp a with h'|h' <;> split at h' <;> simp at h' <;> subst p <;> simp [this]
  have := single_term hv m
  have z : m p.1 = 0 := by omega
  simp only [token,z,Nat.not_lt_zero,if_false] at k
  unfold few at ht; split at ht <;> omega

theorem val_mono (G : Graph g l) (x : V) (p : Port) {n k : Nat} (u : n ≤ k) (s : k ≤ 5) :
    val G x p n ≤ val G x p k := by
  obtain ⟨m,hm,e⟩ := (optimal G x p (Nat.le_trans u s)).witness
  have := (optimal G x p s).bound m (Nat.le_trans hm u)
  omega

theorem star (G : Graph g l) (hx : x ∈ l) (h : (ports g x).Perm [p,q,r])
    (i j k : Nat) (s : i+j+k ≤ 5) :
    load g x + val G x p i + val G x q j + val G x r k ≤ 3 + few (i+j+k+1) := by
  obtain ⟨a,ha,ea⟩ := (optimal G x p (n:=i) (by omega)).witness
  obtain ⟨b,hb,eb⟩ := (optimal G x q (n:=j) (by omega)).witness
  obtain ⟨c,hc,ec⟩ := (optimal G x r (n:=k) (by omega)).witness
  have eq := rooted_count G hx a b c
  have z := layered G (rooted a b c x) (by omega)
  have t := combine G a b c x
  rw [sum_perm h] at t
  simp only [sum_cons,sum_nil] at t
  have ta : token a x p ≤ tokens a b c x p := by unfold token tokens; (repeat' split) <;> omega
  have tb : token b x q ≤ tokens a b c x q := by unfold token tokens; (repeat' split) <;> omega
  have tc : token c x r ≤ tokens a b c x r := by unfold token tokens; (repeat' split) <;> omega
  have le : few (sum l (rooted a b c x)) ≤ few (i+j+k+1) := by unfold few; split <;> split <;> omega
  omega

theorem send_bound (G : Graph g l) (hx : x ∈ l) (h : (ports g x).Perm [p,q,r])
    (i j : Nat) (s : i+j+1 ≤ 5) :
    q.2 + r.2 + (val G x q i + val G x r j) - 1 ≤
      val G p.1 (x,p.2) (i+j+1) := by
  obtain ⟨b,hb,eb⟩ := (optimal G x q (n:=i) (by omega)).witness
  obtain ⟨c,hc,ec⟩ := (optimal G x r (n:=j) (by omega)).witness
  have eq := rooted_count G hx zeroM b c
  have zz : sum l zeroM = 0 := sum0 l
  have z := (optimal G p.1 (x,p.2) s).bound (rooted zeroM b c x) (by omega)
  have t := combine G zeroM b c x
  rw [sum_perm h] at t
  simp only [sum_cons,sum_nil] at t
  have hp : p ∈ ports g x := h.mem_iff.mpr (by simp)
  have a := loop_pay hp zeroM b c
  have wt := weights h
  have tb : token b x q ≤ tokens zeroM b c x q := by unfold token tokens; (repeat' split) <;> omega
  have tc : token c x r ≤ tokens zeroM b c x r := by unfold token tokens; (repeat' split) <;> omega
  omega

end Bound.Short
#print axioms Bound.Short.star
#print axioms Bound.Short.send_bound
