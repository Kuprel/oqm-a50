import Std

/-! The local numerical inequality for the ten-vertex reduction.
All computations below use the Lean kernel. -/
namespace Bound.Short

structure Arm where
  w : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def Valid (x : Arm) : Prop :=
  x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d ∧ x.d ≤ x.e ∧
  x.c + x.w ≤ 2 ∧ x.e + x.w ≤ 3

/-- Maxima from two arms with a shared budget of two, four or five. -/
def two (x y : Arm) := max (max x.b y.b) (x.a + y.a)
def four (x y : Arm) :=
  max (max x.d y.d) (max (x.b + y.b) (max (x.a + y.c) (x.c + y.a)))
def five (x y : Arm) :=
  max (max x.e y.e) (max (max (x.a + y.d) (x.d + y.a))
    (max (x.b + y.c) (x.c + y.b)))

def starTwo (x y z : Arm) := max (two x y) (max (two y z) (two z x))
def starFive (x y z : Arm) :=
  max (max (five x y) (max (five y z) (five z x)))
      (max (max (x.c + y.a + z.a) (max (y.c + z.a + x.a) (z.c + x.a + y.a)))
        (max (x.b + y.b + z.a) (max (y.b + z.b + x.a) (z.b + x.b + y.a))))

def send (w : Nat) (y z : Arm) : Arm :=
  let f := fun t => y.w + z.w + t - 1
  ⟨w, f 0, f (max y.a z.a), f (two y z),
    f (max (max y.c z.c) (max (y.a + z.b) (y.b + z.a))), f (four y z)⟩

/-- A transfer from the side of an edge with the given profile. -/
def price (x : Arm) : Nat :=
  if x.w = 2 then 0
  else if x.w = 1 then
    if x.a = 1 then 10 else if x.b = 1 then (if x.d = 2 then 2 else 1) else 0
  else if x.a = 2 then 20
  else if x.a = 1 then
    if x.b = 2 then (if x.d = 3 then 12 else 11)
    else if x.d = 3 then 9 else if x.c = 2 then 7 else 6
  else if x.d = 3 ∧ x.c > 0 then 6
  else if x.b = 2 then (if x.e = 3 then 6 else 5)
  else if x.b = 1 then
    if x.c = 2 then 4 else if x.d = 2 ∧ x.e = 3 then 2 else 1
  else 0

def load (x y z : Arm) := x.w + y.w + z.w
def bonus (x y z : Arm) :=
  9 * ((decide (x.w = 2)).toNat + (decide (y.w = 2)).toNat + (decide (z.w = 2)).toNat)
    + if x.w > 0 ∧ y.w > 0 ∧ z.w > 0 then 12 else 0

def left (x y z : Arm) :=
  16 * load x y z + bonus x y z + price x + price y + price z
def right (x y z : Arm) :=
  30 + price (send x.w y z) + price (send y.w z x) + price (send z.w x y)

def options : List Arm :=
  (List.range 3).flatMap fun w =>
  (List.range (4-w)).flatMap fun e =>
  (List.range (e+1)).flatMap fun d =>
  (List.range (min (2-w) d + 1)).flatMap fun c =>
  (List.range (c+1)).flatMap fun b =>
  (List.range (b+1)).map fun a => ⟨w,a,b,c,d,e⟩

theorem mem_options {x : Arm} (h : Valid x) : x ∈ options := by
  rcases x with ⟨w,a,b,c,d,e⟩
  simp only [Valid] at h
  simp only [options, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨w, by omega, e, by omega, d, by omega, c, by omega, b, by omega, a, by omega, rfl⟩

def test (x y z : Arm) : Bool :=
  if load x y z + starTwo x y z ≤ 3 then
    if load x y z + starFive x y z ≤ 4 then decide (left x y z ≤ right x y z)
    else true
  else true

/-- Check only triples taken in list order, with repetition. -/
def pairs (x : Arm) : List Arm → Bool
  | [] => true
  | y::ys => (y::ys).all (test x y) && pairs x ys

def checkRow : List Arm → Bool
  | [] => true
  | x::xs => pairs x (x::xs)

def Rows (n : Nat) := ∀ i, i < n → checkRow (options.drop i) = true

theorem extend {n : Nat} (h : checkRow (options.drop n) = true) (prev : Rows n) : Rows (n+1) := by
  intro i hi
  by_cases e : i = n
  · exact e.symm ▸ h
  exact prev i (by omega)

-- Independent declarations let Lean check disjoint ranges in parallel.
set_option maxHeartbeats 1000000000

private theorem emptyRows : Rows 0 := by intro i hi; omega

private theorem through3 (prev : Rows 0) : Rows 3 := by
  refine extend ?_ (extend ?_ (extend ?_ prev))
  all_goals as_aux_lemma => decide +kernel

private theorem through6 (prev : Rows 3) : Rows 6 := by
  refine extend ?_ (extend ?_ (extend ?_ prev))
  all_goals as_aux_lemma => decide +kernel

private theorem through9 (prev : Rows 6) : Rows 9 := by
  refine extend ?_ (extend ?_ (extend ?_ prev))
  all_goals as_aux_lemma => decide +kernel

private theorem through12 (prev : Rows 9) : Rows 12 := by
  refine extend ?_ (extend ?_ (extend ?_ prev))
  all_goals as_aux_lemma => decide +kernel

private theorem through16 (prev : Rows 12) : Rows 16 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ prev)))
  all_goals as_aux_lemma => decide +kernel

private theorem through20 (prev : Rows 16) : Rows 20 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ prev)))
  all_goals as_aux_lemma => decide +kernel

private theorem through24 (prev : Rows 20) : Rows 24 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ prev)))
  all_goals as_aux_lemma => decide +kernel

private theorem through29 (prev : Rows 24) : Rows 29 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ prev))))
  all_goals as_aux_lemma => decide +kernel

private theorem through35 (prev : Rows 29) : Rows 35 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ prev)))))
  all_goals as_aux_lemma => decide +kernel

private theorem through43 (prev : Rows 35) : Rows 43 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ prev)))))))
  all_goals as_aux_lemma => decide +kernel

private theorem through64 (prev : Rows 43) : Rows 64 := by
  refine extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ (extend ?_ prev))))))))))))))))))))
  all_goals as_aux_lemma => decide +kernel

theorem exhaustive : Rows 64 :=
  emptyRows |> through3 |> through6 |> through9 |> through12 |> through16 |>
  through20 |> through24 |> through29 |> through35 |> through43 |> through64

private theorem send_symm (w : Nat) (y z : Arm) : send w y z = send w z y := by
  unfold send two four
  rw [Nat.add_comm z.w y.w]
  congr 1 <;> ac_rfl

private theorem rotate (x y z : Arm) : test x y z = test y z x := by
  have hl : load x y z = load y z x := by unfold load; ac_rfl
  have h₂ : starTwo x y z = starTwo y z x := by unfold starTwo; ac_rfl
  have h₅ : starFive x y z = starFive y z x := by unfold starFive; ac_rfl
  have hb : bonus x y z = bonus y z x := by
    unfold bonus
    split <;> split <;> first | ac_rfl | omega
  have ha : left x y z = left y z x := by unfold left; rw [hl,hb]; ac_rfl
  have hr : right x y z = right y z x := by unfold right; ac_rfl
  unfold test
  rw [hl,h₂,h₅,ha,hr]

private theorem flip (x y z : Arm) : test x y z = test x z y := by
  have hl : load x y z = load x z y := by unfold load; ac_rfl
  have h₂ : starTwo x y z = starTwo x z y := by unfold starTwo two; ac_rfl
  have h₅ : starFive x y z = starFive x z y := by unfold starFive five; ac_rfl
  have hb : bonus x y z = bonus x z y := by
    unfold bonus
    split <;> split <;> first | ac_rfl | omega
  have ha : left x y z = left x z y := by unfold left; rw [hl,hb]; ac_rfl
  have hr : right x y z = right x z y := by
    unfold right
    rw [send_symm x.w y z, send_symm y.w z x, send_symm z.w x y]
    ac_rfl
  unfold test
  rw [hl,h₂,h₅,ha,hr]

theorem pairs_ok {x y z : Arm} {l : List Arm} (p : pairs x l = true) (hy : y ∈ l)
    (hz : z ∈ l) : test x y z = true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [pairs,Bool.and_eq_true,List.all_eq_true] at p
    rcases List.mem_cons.mp hy with rfl | hy
    · exact p.1 _ hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [flip]; exact p.1 _ hy
    exact ih p.2 hy hz

theorem rows_ok {x y z : Arm} {l : List Arm}
    (h : ∀ i, i < l.length → checkRow (l.drop i) = true)
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) : test x y z = true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have p : pairs a (a::l) = true := h 0 (by simp)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pairs_ok p hy hz
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [rotate]; exact pairs_ok p hz hx
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [← rotate z x y]
      exact pairs_ok p hx hy
    exact ih (fun i hi => h (i+1) (by simp [hi])) hx hy hz

theorem charge {x y z : Arm} (hx : Valid x) (hy : Valid y) (hz : Valid z)
    (h₂ : load x y z + starTwo x y z ≤ 3)
    (h₅ : load x y z + starFive x y z ≤ 4) : left x y z ≤ right x y z := by
  have size : options.length = 64 := by decide +kernel
  have h := rows_ok (fun i hi => exhaustive i (by omega))
    (mem_options hx) (mem_options hy) (mem_options hz)
  simpa [test,h₂,h₅] using h

end Bound.Short
#print axioms Bound.Short.charge
