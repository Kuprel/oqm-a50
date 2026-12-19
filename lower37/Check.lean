import Std

/-! A kernel-evaluable checker for branching on interval bounds.
Each variable has a six-bit lower and upper bound. An unmodified upper
bound is 63. The bit stream only chooses splits and names contradictions. -/
namespace Bound.Check
def get (a i : Nat) := a / (64^i) % 64
def put (a i v : Nat) := a % (64^i) + 64^i * (v + 64*(a / (64^i) / 64))

theorem lookup (a i v j : Nat) (h : v < 64) :
    get (put a i v) j = if j = i then v else get a j := by
  have pos (k : Nat) : 0 < 64^k := Nat.pow_pos (by decide)
  have eq : put a i v / 64^i = v + 64*(a / (64^i) / 64) := by
    unfold put
    rw [Nat.add_mul_div_left _ _ (pos i),Nat.div_eq_of_lt (Nat.mod_lt _ (pos i)),Nat.zero_add]
  unfold get
  split
  · subst j; rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · rename_i ne
    by_cases lt : j < i
    · have dvd : 64^j * 64 ∣ 64^i := by
        rw [← Nat.pow_succ]
        exact Nat.pow_dvd_pow 64 lt
      rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a]
      rw [← Nat.mod_mod_of_dvd (put a i v) dvd]
      unfold put; rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_mod_of_dvd _ dvd]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
      rw [hk,Nat.pow_add,Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul a,
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul a,eq,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
        Nat.div_eq_of_lt h,Nat.zero_add]

abbrev Values := Nat → Nat
def high (b i : Nat) := 63 - get b i
def Fits (x : Values) (a b : Nat) := ∀ i, get a i ≤ x i ∧ x i ≤ high b i

def ten := [0,1,2,3,4,5,6,7,8,9]
def cost (d : Nat) := if d ≤ 2 then 3 else if d = 3 then 2 else 0
def adj (x : Values) (i j : Nat) := x (10 + 10*min i j + max i j)
def ends (x : Values) (i j : Nat) := if i = j then 2 * adj x i j else adj x i j
def port (x : Values) (p j : Nat) := x (110+10*p+j)
def exempt (x : Values) (i : Nat) := x (310+i)
def total (s : List Nat) (f : Values) := (s.map f).sum
def volume (x : Values) (s : List Nat) (p : List Nat) := total s x + 3*p.length
def inner (x : Values) (s : List Nat) (p : List Nat) :=
  total s (fun i => total s (ends x i)) + 2*total p (fun i => total s (port x i))
def legal (s p : List Nat) : Prop := s.Nodup ∧ (∀ i ∈ s, i < 10) ∧ p.length ≤ 2 ∧
    (p.map (· / 2)).Nodup ∧ ∀ i ∈ p, i < 20 ∧ i/2 ∉ s
instance (s p : List Nat) : Decidable (legal s p) := by unfold legal; infer_instance

structure Model (x : Values) : Prop where
  cap : ∀ i, x i ≤ 63
  minimum : ∀ i, i < 10 → 2 ≤ x i
  order : ∀ i j, i ≤ j → j < 10 → x i ≤ x j
  degree : total ten x = 46
  low : total ten (fun i => cost (x i)) ≤ 7
  row : ∀ i, i < 10 → total ten (ends x i) = x i
  sorted : ∀ i j, i+1 < j → j < 10 → x (j-1) = x j →
    (∀ k, k < i → adj x k (j-1) = adj x k j) → adj x i j ≤ adj x i (j-1)
  supply : ∀ i j, i < 10 → j < 10 → port x (2*i) j + port x (2*i+1) j ≤ ends x i j
  need : ∀ p, p < 20 → 4 ≤ x (p/2) → exempt x (p/2) = 0 → 2 ≤ total ten (port x p)
  exception : ∀ i j, i < 10 → j < 10 → 0 < exempt x i → 0 < exempt x j → i = j
  cut : ∀ s p, legal s p → volume x s p ≤ 23 →
    (p = [] → 0 < inner x s p → 8 ≤ volume x s p) ∧
    (2*(p.length+2) ≤ inner x s p → inner x s p + 9 ≤ volume x s p)

def conflict (lo hi : Values) (s p : List Nat) : Bool :=
  decide (legal s p) && decide (volume hi s p ≤ 23) &&
    ((p.isEmpty && decide (0 < inner lo s p) && decide (volume hi s p < 8)) ||
      (decide (2*(p.length+2) ≤ inner lo s p) &&
       decide (volume hi s p < inner lo s p + 9)))

def known (lo hi : Values) (a b : Nat) :=
  (hi a == lo b && hi b == lo a)
def same (lo hi : Values) (i j : Nat) :=
  known lo hi (j-1) j && (List.range i).all (fun k =>
    known (adj lo k) (adj hi k) (j-1) j)

/-- A leaf checks one necessary condition, using just the needed bounds. -/
def fail (lo hi : Values) (k i j : Nat) : Bool :=
  match k with
  | 1 => i < 10 && (hi i < 2 || hi i < lo (i-1))
  | 2 => i < 10 && 46 < total ten (fun j => lo (min j i))
  | 3 => total ten hi < 46
  | 4 => 7 < total ten (fun j => cost (hi j))
  | 5 => i < 10 && (hi i < total ten (ends lo i) || total ten (ends hi i) < lo i)
  | 6 => j < 10 && i+1 < j && same lo hi i j && adj hi i (j-1) < adj lo i j
  | 7 => i < 10 && j < 10 && ends hi i j < port lo (2*i) j + port lo (2*i+1) j
  | 8 => i < 20 && 4 ≤ lo (i/2) && exempt hi (i/2) == 0 && total ten (port hi i) < 2
  | 9 => i < 10 && j < 10 && i != j && 0 < exempt lo i && 0 < exempt lo j
  | _ => false

def group (w : Nat) := ten.filter (fun i => w / (2^i) % 2 == 1)
def pick (i : Nat) : List Nat := if i = 0 then [] else [i-1]
def leaf (lo hi : Values) (w : Nat) : Bool :=
  if w % 16 = 10 then
    conflict lo hi (group (w/16)) (pick (w/16384%32) ++ pick (w/524288%32))
  else fail lo hi (w%16) (w/16%32) (w/512%32)

/-- Preorder tree of 32-bit instructions. An internal node splits one
coordinate above or below a threshold and records its left subtree size. -/
def check : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1, a, b, t =>
    let w := t % 4294967296
    if w % 16 = 0 then
      let i := w/16%512
      let m := w/8192%64
      let k := 2^(32*(w/524288))
      let rest := t/4294967296
      check n a (put b i (63-m)) (rest%k) &&
        check n (put a i (m+1)) b (rest/k)
    else leaf (get a) (high b) w

theorem mono {a b : Values} (s : List Nat) (h : ∀ i ∈ s, a i ≤ b i) : total s a ≤ total s b := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem mem {i : Nat} (h : i ∈ ten) : i < 10 := by simp [ten] at h; omega
theorem eMono {x y : Values} (h : ∀ i, x i ≤ y i) (i j : Nat) : ends x i j ≤ ends y i j := by
  unfold ends adj; split
  · exact Nat.mul_le_mul_left _ (h _)
  · exact h _

theorem iMono {x y : Values} (h : ∀ i, x i ≤ y i) (s p : List Nat) :
    inner x s p ≤ inner y s p :=
  Nat.add_le_add (mono _ fun i _ => mono _ fun j _ => eMono h i j)
    (Nat.mul_le_mul_left _ (mono _ fun _ _ => mono _ fun _ _ => h _))

variable {x lo hi : Values}
theorem noCut (m : Model x) (l : ∀ i, lo i ≤ x i) (h : ∀ i, x i ≤ hi i)
    (s p : List Nat) : conflict lo hi s p = false := by
  apply Bool.eq_false_iff.mpr
  change ¬ _ = true
  simp only [conflict,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.isEmpty_iff]
  rintro ⟨⟨z,b⟩,bad⟩
  have v : volume x s p ≤ volume hi s p := Nat.add_le_add_right (mono _ fun i _ => h _) _
  have w := iMono l s p
  have := m.cut _ _ z (by omega)
  rcases bad with ⟨⟨e,_⟩,_⟩ | b
  · have := this.1 e; omega
  · omega

theorem same_eq (l : ∀ i, lo i ≤ x i) (h : ∀ i, x i ≤ hi i)
    {i j : Nat} (u : known lo hi i j = true) : x i = x j := by
  simp [known] at u
  have := l i; have := l j; have := h i; have := h j; omega

theorem noFail (m : Model x) (l : ∀ i, lo i ≤ x i) (h : ∀ i, x i ≤ hi i)
    (k i j : Nat) : fail lo hi k i j = false := by
  apply Bool.eq_false_iff.mpr
  change ¬ _ = true
  unfold fail; split <;> simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.false_eq_true,not_false_eq_true]
  · rintro ⟨u,b⟩
    have := m.minimum i u; have := m.order (i-1) i (by omega) u; have := h i; have := l (i-1)
    omega
  · rintro ⟨_,b⟩
    have z : total ten (fun j => lo (min j i)) ≤ total ten x :=
      mono _ (fun j hj => Nat.le_trans (l _) (m.order _ _ (Nat.min_le_left _ _) (mem hj)))
    have := m.degree; omega
  · intro b; have := mono ten (fun i _ => h i); have := m.degree; omega
  · intro b
    have z : total ten (fun i => cost (hi i)) ≤ total ten (fun i => cost (x i)) := by
      apply mono; intro i _; have := h i; unfold cost; (repeat' split) <;> omega
    have := m.low; omega
  · rintro ⟨u,b⟩
    have := mono ten (fun j _ => eMono l i j)
    have := mono ten (fun j _ => eMono h i j)
    have := m.row i u; have := l i; have := h i; omega
  · rintro ⟨⟨⟨u,v⟩,a⟩,b⟩
    simp only [same,Bool.and_eq_true,List.all_eq_true,List.mem_range] at a
    have z := m.sorted i j v u (same_eq l h a.1) (fun k hk =>
      same_eq (x:=adj x k) (fun _ => l _) (fun _ => h _) (a.2 k hk))
    exact Nat.not_le_of_lt b (Nat.le_trans (show adj lo i j ≤ adj x i j from l _)
      (Nat.le_trans z (show adj x i (j-1) ≤ adj hi i (j-1) from h _)))
  · rintro ⟨⟨u,v⟩,b⟩
    exact Nat.not_le_of_lt b (Nat.le_trans (Nat.add_le_add (l _) (l _))
      (Nat.le_trans (m.supply _ _ u v) (eMono h i j)))
  · rintro ⟨⟨⟨u,v⟩,a⟩,b⟩
    have z : exempt x (i/2) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (h _) (Nat.le_of_eq a))
    exact Nat.not_le_of_lt b (Nat.le_trans (m.need i u (Nat.le_trans v (l _)) z)
      (mono _ fun _ _ => h _))
  · rintro ⟨⟨⟨⟨u,v⟩,ne⟩,a⟩,b⟩
    exact ne (m.exception i j u v (Nat.lt_of_lt_of_le a (l _)) (Nat.lt_of_lt_of_le b (l _)))

def Blocked (a b : Nat) := ∀ x, Model x → Fits x a b → False
theorem branch {a b : Nat} (i m : Nat) (small : m < 63)
    (left : Blocked a (put b i (63-m))) (right : Blocked (put a i (m+1)) b) :
    Blocked a b := by
  intro v M h
  by_cases le : v i ≤ m
  · apply left v M
    intro j
    refine ⟨(h j).1,?_⟩
    rw [high,lookup _ _ _ _ (by omega)]
    split
    · subst j; omega
    · exact (h j).2
  · apply right v M
    intro j
    refine ⟨?_,(h j).2⟩
    rw [lookup _ _ _ _ (by omega)]
    split
    · subst j; omega
    · exact (h j).1

theorem sound (n a b t : Nat) (ok : check n a b t = true) : Blocked a b := by
  induction n generalizing a b t with
  | zero => contradiction
  | succ n ih =>
    simp only [check] at ok
    split at ok
    · obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp ok
      by_cases z : t % 4294967296 / 8192 % 64 < 63
      · exact branch _ _ z (ih _ _ _ left) (ih _ _ _ right)
      · intro x m h
        apply ih _ _ _ left x m
        have eq : t % 4294967296 / 8192 % 64 = 63 := by omega
        intro j
        refine ⟨(h j).1,?_⟩
        rw [high,eq,lookup _ _ _ _ (by decide)]
        split
        · simpa using m.cap j
        · exact (h j).2
    · intro x m h
      have l := fun i => (h i).1
      have u := fun i => (h i).2
      unfold leaf at ok
      split at ok
      · rw [noCut m l u] at ok; contradiction
      · rw [noFail m l u] at ok; contradiction

end Bound.Check
#print axioms Bound.Check.sound
