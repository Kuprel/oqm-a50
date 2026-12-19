import lower37.Cuts
import Bound.Lower

/-! A simultaneous family of cuts. Coordinate zero is the original cut.
The other coordinates can each leave out a different output. Keeping a
histogram of the output colors avoids naming or ordering parallel edges. -/
namespace Bound.Short
open Golay
abbrev Color := Nat → Bool
abbrev Coloring := V → Color
abbrev Test := Sum Nat (Color → Nat)
abbrev Bill := Test → Nat
def wire (p : Color) : Bill
  | .inl _ => 0
  | .inr f => f p
def cost (u v : Color) : Bill
  | .inl i => diff (u i) (v i)
  | .inr _ => 0
def plus (a b : Bill) : Bill := fun i => a i + b i
infixl:65 " ⊕ₙ " => plus
def blank : Bill := fun _ => 0
@[simp] theorem cost_self (u : Color) : cost u u = blank := by
  funext i; cases i <;> simp [cost,diff,blank]
theorem cost_comm (u v : Color) : cost u v = cost v u := by
  funext i; cases i <;> simp [cost,diff,Bool.xor_comm]
@[simp] theorem zero_plus (a : Bill) : blank ⊕ₙ a = a := by funext i; simp [blank,plus]
@[simp] theorem plus_zero (a : Bill) : a ⊕ₙ blank = a := by funext i; simp [blank,plus]

inductive Path (u v : Color) : Nat → Bill → Prop
  | none : Path u v 0 (cost u v)
  | one (a : Color) : Path u v 1 (cost u a ⊕ₙ cost a v ⊕ₙ wire a)
  | two (a b : Color) : Path u v 2
      (cost u a ⊕ₙ cost a b ⊕ₙ cost b v ⊕ₙ wire a ⊕ₙ wire b)

theorem Path.rev {u v : Color} {n : Nat} {d : Bill} (h : Path u v n d) :
    Path v u n d := by
  cases h with
  | none => rw [cost_comm]; exact .none
  | one a =>
    have k := @Path.one v u a
    rw [cost_comm v a,cost_comm a u] at k
    refine Eq.mp (congrArg (Path v u _) ?_) k
    funext i; simp only [plus]; omega
  | two a b =>
    have k := @Path.two v u b a
    rw [cost_comm v b,cost_comm b a,cost_comm a u] at k
    refine Eq.mp (congrArg (Path v u _) ?_) k
    funext i; simp only [plus]; omega

inductive Run (f : Coloring) : Net → Bill → Prop
  | nil : Run f [] blank
  | cons {e : Edge} {g : Net} {a b : Bill} :
      Path (f e.u) (f e.v) e.w a → Run f g b → Run f (e::g) (a ⊕ₙ b)

variable {f : Coloring} {g r : Net} {b : Bill}
theorem Run.perm (h : g.Perm r) : Run f r b → Run f g b := by
  induction h generalizing b with
  | nil => exact id
  | cons _ _ ih =>
    intro h; cases h with | cons p q => exact .cons p (ih q)
  | swap _ _ _ =>
    intro h; cases h with | cons p q =>
      cases q with | cons s t =>
        have x := Run.cons s (Run.cons p t)
        refine Eq.mp (congrArg (Run f _) ?_) x
        funext i; simp only [plus]; omega
  | trans _ _ i j => exact fun p => i (j p)

theorem Run.move (h : Reorder g r) : Run f r b → Run f g b := by
  induction h generalizing b with
  | perm p => exact Run.perm p
  | cons _ _ ih =>
    intro h; cases h with | cons p q => exact .cons p (ih q)
  | flip x y w l =>
    intro h; cases h with | cons p q => exact .cons p.rev q
  | trans _ _ i j => exact fun p => i (j p)

theorem Run.change {t : Coloring} (h : Run f g b)
    (eq : ∀ x, 0 < deg g x → t x = f x) : Run t g b := by
  induction h with
  | nil => exact .nil
  | @cons e g a b p q ih =>
    apply Run.cons _ (ih (fun x hx => eq x (by rw [deg_cons]; omega)))
    have z := ends_pos (g:=e::g) (e:=e) List.mem_cons_self
    rwa [eq _ z.1,eq _ z.2]

def leaves (L : List V) (f : Coloring) : Bill := fun i => sum L (fun x => wire (f x) i)
@[simp] theorem leaves_nil : leaves [] f = blank := by funext i; rfl
@[simp] theorem leaves_cons (x : V) (L : List V) :
    leaves (x::L) f = wire (f x) ⊕ₙ leaves L f := by funext i; simp [leaves,plus]

def Legal (F : Family) (b : Bill) :=
  ∃ s : Wire → Color, (∀ i, Enc F (fun j => s j i) (b (.inl i))) ∧
    ∀ p, total (fun j => p (s j)) = b (.inr p)
def Routes (F : Family) (g : Net) (L : List V) :=
  ∀ (f : Coloring) (b : Bill), Run f g b → Legal F (leaves L f ⊕ₙ b)

theorem start {F : Family} (q : Wire → V) (plain : ∀ e ∈ g, e.w = 0)
    (encode : ∀ f, Enc F (fun i => f (q i)) (cut g f)) :
    Routes F g (wires.map q) := by
  intro f b r
  have h (t : Net) (d : Bill) (run : Run f t d) (h : ∀ e ∈ t, e.w = 0) :
      (∀ i, d (.inl i) = cut t (fun j => f j i)) ∧ (∀ p, d (.inr p) = 0) := by
    induction run with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | @cons e t a b u v ih =>
      obtain ⟨a',b'⟩ := ih (fun _ z => h _ (List.mem_cons_of_mem _ z))
      have eq := h e List.mem_cons_self
      rw [eq] at u
      cases u
      exact ⟨fun i => by simp [plus,cost,a'], fun p => by simp [plus,cost,b']⟩
  obtain ⟨a,z⟩ := h g b r plain
  refine ⟨fun i => f (q i),?_,?_⟩
  · intro i
    have zero : leaves (wires.map q) f (.inl i) = 0 := by
      change sum _ (fun _ => 0) = 0
      suffices ∀ l : List V, sum l (fun _ => 0) = 0 from this _
      intro l; induction l <;> simp_all only [sum_cons,sum_nil,Nat.zero_add]
    rw [plus,zero,a,Nat.zero_add]; exact encode (fun j => f j i)
  · intro p; simp [plus,z,leaves,wire,total,over,sum,Function.comp_def]

theorem splice {u v : Color} {s t : Nat} {d : Bill} (le : 1+s+t ≤ 2)
    (p : Path u v (1+s+t) d) :
    ∃ y a b, Path y u s a ∧ Path y v t b ∧ d = wire y ⊕ₙ a ⊕ₙ b := by
  have cases' : s = 0 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases p with | one x =>
      refine ⟨x,_,_,.none,.none,?_⟩
      rw [cost_comm u x]; funext i; simp only [plus]; omega
  · cases p with | two x y =>
      refine ⟨x,_,_,.none,.one y,?_⟩
      rw [cost_comm u x]; funext i; simp only [plus]; omega
  · cases p with | two x y =>
      refine ⟨y,_,_,.one x,.none,?_⟩
      rw [cost_comm u x,cost_comm x y]; funext i; simp only [plus]; omega

theorem contract {x y a d s t : Nat} {L : List V} {F : Family}
    (c : Frame (branch x y a d s t g) (x::L))
    (h : Routes F (branch x y a d s t g) (x::L)) :
    Routes F (⟨a,d,1+s+t⟩::g) L := by
  have hx : x ∈ x::L := by simp
  obtain ⟨ny,dy⟩ := frame_end c hx
  have na := cannot_share s c hx
  have nb := cannot_share t ((samePerm ((List.Perm.swap _ _ _).cons _)).move c) hx
  have xa : x ≠ a := by intro e; subst a; contradiction
  have xd : x ≠ d := by intro e; subst d; contradiction
  have dx := (c.terminal _ hx).1
  simp only [branch,deg_cons,hit_self] at dx dy
  have ya : y ≠ a := by intro e; subst a; simp only [hit_self] at dy; omega
  have yd : y ≠ d := by intro e; subst d; simp only [hit_self] at dy; omega
  intro f bill rr
  cases rr with | cons p q =>
    obtain ⟨v,i,j,pi,pj,eq⟩ := splice ((squeeze c).legal _ List.mem_cons_self) p
    let f' : Coloring := fun z => if x = z ∨ y = z then v else f z
    have leaf : leaves L f' = leaves L f := by
      funext k; apply sum_eq; intro z hz
      have xz : x ≠ z := by intro e; subst z; exact (List.nodup_cons.mp c.nd).1 hz
      have yz : y ≠ z := by intro e; subst z; exact ny (List.mem_cons_of_mem _ hz)
      simp [f',xz,yz]
    have fx : f' x = v := by simp [f']
    have fy : f' y = v := by simp [f']
    have p1 : Path (f' y) (f' a) s i := by simpa [f',xa,ya] using pi
    have p2 : Path (f' y) (f' d) t j := by simpa [f',xd,yd] using pj
    have r' := q.change (t:=f') (by
      intro z hz
      have xz : x ≠ z := by intro e; subst z; omega
      have yz : y ≠ z := by intro e; subst z; omega
      simp [f',xz,yz])
    have pr := h f' _ (.cons .none (.cons p1 (.cons p2 r')))
    simp only [leaves_cons,leaf,fx,fy,cost_self,zero_plus] at pr
    rw [eq]
    refine Eq.mp (congrArg (Legal F) ?_) pr
    funext k; simp only [plus]; omega

theorem reduce {L : List V} {F : Family} (c : Frame g L) (k : Rigid g L)
    (r : Routes F g L) :
    ∃ t, Core t ∧ Rigid t [] ∧ Routes F t [] ∧ mass t = mass g + L.length ∧
      t.length + 2*L.length = g.length := by
  induction L generalizing g with
  | nil => exact ⟨g, ⟨c.legal,fun x => c.rest x (by simp),c.safe⟩,k,r,rfl,rfl⟩
  | cons x L ih =>
    obtain ⟨y,a,d,s,t,u,h⟩ := shape c
    obtain ⟨w,c',k',r',hw,lw⟩ := ih (squeeze (h.move c))
      (squeeze_rigid (h.move c) (sameRigid h k))
      (contract (h.move c) (fun f b z => r f b (z.move h.order)))
    refine ⟨w,c',k',r',?_⟩
    rw [h.wt,h.size]
    simp only [branch,mass_cons,List.length_cons] at hw lw ⊢
    omega

end Bound.Short
#print axioms Bound.Short.reduce
