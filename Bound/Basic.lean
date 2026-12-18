import Std

/-! Finite multigraphs, with an edge weight counting output attachments. -/
namespace Bound

abbrev V := Nat
abbrev Paint := V → Bool
structure Edge where
  u : V
  v : V
  w : Nat
  deriving DecidableEq
abbrev Net := List Edge

def hit (x y : V) : Nat := (decide (x = y)).toNat
def diff (x y : Bool) : Nat := (x ^^ y).toNat

def sum {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem sum_nil {α : Type} (f : α → Nat) : sum [] f = 0 := rfl
@[simp] theorem sum_cons {α : Type} (x : α) (l : List α) (f : α → Nat) :
    sum (x::l) f = f x + sum l f := by simp [sum]

theorem sum_perm {α : Type} {a b : List α} (h : a.Perm b) (f : α → Nat) : sum a f = sum b f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sum_cons,ih]
  | swap _ _ _ => simp only [sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem sum_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [sum_cons,sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem sum_eq {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : sum l f = sum l g := by
  unfold sum
  rw [List.map_eq_map_iff.mpr h]

def deg (g : Net) (x : V) := sum g fun e => hit x e.u + hit x e.v
def load (g : Net) (x : V) := sum g fun e => (hit x e.u + hit x e.v)*e.w
def cut (g : Net) (f : Paint) := sum g fun e => diff (f e.u) (f e.v)
def mass (g : Net) := sum g Edge.w
def inside (g : Net) (f : Paint) := sum g fun e => if f e.u && f e.v then e.w else 0
def touch (g : Net) (f : Paint) := sum g fun e => if f e.u || f e.v then e.w else 0

@[simp] theorem hit_self (x : V) : hit x x = 1 := by simp [hit]
theorem hit_ne {x y : V} (h : x ≠ y) : hit x y = 0 := by simp [hit,h]
theorem hit_le (x y : V) : hit x y ≤ 1 := by unfold hit; cases decide (x = y) <;> decide

@[simp] theorem deg_cons (e : Edge) (g : Net) (x : V) :
    deg (e::g) x = hit x e.u + hit x e.v + deg g x := sum_cons _ _ _
@[simp] theorem cut_cons (e : Edge) (g : Net) (f : Paint) :
    cut (e::g) f = diff (f e.u) (f e.v) + cut g f := sum_cons _ _ _
@[simp] theorem mass_cons (e : Edge) (g : Net) : mass (e::g) = e.w + mass g := sum_cons _ _ _
@[simp] theorem inside_cons (e : Edge) (g : Net) (f : Paint) :
    inside (e::g) f = (if f e.u && f e.v then e.w else 0) + inside g f := sum_cons _ _ _
@[simp] theorem touch_cons (e : Edge) (g : Net) (f : Paint) :
    touch (e::g) f = (if f e.u || f e.v then e.w else 0) + touch g f := sum_cons _ _ _
@[simp] theorem load_cons (e : Edge) (g : Net) (x : V) :
    load (e::g) x = (hit x e.u + hit x e.v)*e.w + load g x := sum_cons _ _ _

theorem ends_pos {g : Net} {e : Edge} (h : e ∈ g) : 0 < deg g e.u ∧ 0 < deg g e.v := by
  have eq (x : V) : deg g x = (hit x e.u + hit x e.v) + deg (g.erase e) x :=
    (sum_perm (List.perm_cons_erase h) _).trans (deg_cons _ _ x)
  rw [eq e.u,eq e.v,hit_self,hit_self]; omega

theorem absent {g : Net} {x : V} (h : deg g x = 0) {e : Edge} (he : e ∈ g) :
    x ≠ e.u ∧ x ≠ e.v := by
  obtain ⟨hu,hv⟩ := ends_pos he
  constructor <;> intro eq <;> subst x <;> omega

theorem agree {g : Net} {f t : Paint} (h : ∀ x, 0 < deg g x → f x = t x) :
    cut g f = cut g t ∧ inside g f = inside g t ∧ touch g f = touch g t := by
  unfold cut inside touch
  refine ⟨sum_eq ?_, sum_eq ?_, sum_eq ?_⟩ <;> intro e he <;>
    rw [h _ (ends_pos he).1, h _ (ends_pos he).2]

/-- If every selected internal attachment fits in a set of six outputs, the
boundary must accommodate up to six outputs including boundary attachments. -/
def Safe (g : Net) (leaves : List V) : Prop :=
  ∀ f : Paint, sum leaves (fun x => (f x).toNat) + inside g f ≤ 6 →
    min (sum leaves (fun x => (f x).toNat) + touch g f) 6 ≤ cut g f

end Bound
