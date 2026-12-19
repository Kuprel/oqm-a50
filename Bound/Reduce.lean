import Bound.Density

namespace Bound

/-- Each named output has one plain edge and every internal vertex has degree three.
Unused vertex numbers have degree zero. -/
structure Frame (g : Net) (L : List V) : Prop where
  nd : L.Nodup
  legal : ∀ e ∈ g, e.w ≤ 2
  terminal : ∀ x ∈ L, deg g x = 1 ∧ load g x = 0
  rest : ∀ x, x ∉ L → deg g x = 0 ∨ deg g x = 3
  safe : Safe g L

/-- Allowed relabellings of the edge list, retaining each edge separately. -/
inductive Reorder : Net → Net → Prop
  | perm {a b : Net} : a.Perm b → Reorder a b
  | flip (x y w : Nat) (r : Net) : Reorder (⟨x,y,w⟩::r) (⟨y,x,w⟩::r)
  | cons {a b : Net} (e : Edge) : Reorder a b → Reorder (e::a) (e::b)
  | trans {a b c : Net} : Reorder a b → Reorder b c → Reorder a c

structure Same (g r : Net) : Prop where
  size : g.length = r.length
  wt : mass g = mass r
  maxW : (∀ e ∈ g, e.w ≤ 2) ↔ (∀ e ∈ r, e.w ≤ 2)
  d : deg g = deg r
  l : load g = load r
  c : cut g = cut r
  i : inside g = inside r
  t : touch g = touch r
  order : Reorder g r

theorem Same.trans {a b c : Net} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨h.size.trans k.size,h.wt.trans k.wt,h.maxW.trans k.maxW,h.d.trans k.d,
   h.l.trans k.l,h.c.trans k.c,h.i.trans k.i,h.t.trans k.t,h.order.trans k.order⟩

theorem Same.pre {g r : Net} (h : Same g r) (e : Edge) : Same (e::g) (e::r) := by
  refine ⟨by simp [h.size], by simp [h.wt], by simp [h.maxW], ?_,?_,?_,?_,?_,.cons e h.order⟩ <;>
    funext a <;> simp only [deg_cons,load_cons,cut_cons,inside_cons,touch_cons,h.d,h.l,h.c,h.i,h.t]

theorem Same.move {g r : Net} {L : List V} (h : Same g r) (a : Frame g L) : Frame r L := by
  refine ⟨a.nd,h.maxW.mp a.legal,?_,?_,?_⟩
  · rw [← h.d,← h.l]; exact a.terminal
  · rw [← h.d]; exact a.rest
  · unfold Safe; rw [← h.c,← h.i,← h.t]; exact a.safe

theorem samePerm {a b : Net} (h : a.Perm b) : Same a b :=
  ⟨h.length_eq, sum_perm h _, by simp only [h.mem_iff], funext (fun _ => sum_perm h _),
    funext (fun _ => sum_perm h _), funext (fun _ => sum_perm h _),
    funext (fun _ => sum_perm h _),funext (fun _ => sum_perm h _),.perm h⟩

theorem sameFlip (x y : V) (w : Nat) (r : Net) :
    Same (⟨x,y,w⟩::r) (⟨y,x,w⟩::r) := by
  refine ⟨rfl,rfl,by simp,?_,?_,?_,?_,?_,.flip _ _ _ _⟩
  · funext a; simp [Nat.add_comm]
  · funext a; simp [Nat.add_comm]
  · funext a; simp [diff,Bool.xor_comm]
  · funext a; simp [and_comm]
  · funext a; simp [or_comm]

theorem extract {g : Net} {x : V} (h : 0 < deg g x) :
    ∃ y r w, Same g (⟨x,y,w⟩::r) := by
  have k : ∃ e ∈ g, x = e.u ∨ x = e.v := by
    induction g with
    | nil => exact False.elim (Nat.lt_irrefl _ h)
    | cons e g ih =>
      by_cases a : x = e.u ∨ x = e.v
      · exact ⟨e,List.mem_cons_self,a⟩
      rw [deg_cons,hit_ne (not_or.mp a).1,hit_ne (not_or.mp a).2] at h
      obtain ⟨u,t,b⟩ := ih (by omega)
      exact ⟨u,List.mem_cons_of_mem _ t,b⟩
  obtain ⟨⟨a,b,w⟩,he,eq⟩ := k
  have p := samePerm (List.perm_cons_erase he)
  rcases eq with eq|eq
  · subst x; exact ⟨b,_,w,p⟩
  · subst x; exact ⟨a,_,w,p.trans (sameFlip _ _ _ _)⟩

theorem leafSum (L l : List V) (nd : L.Nodup) (nl : l.Nodup) :
    sum L (fun x => (sel l x).toNat) = sum l (fun x => (sel L x).toNat) := by
  induction l with
  | nil =>
    have aux (t : List V) : sum t (fun _ => 0) = 0 := by induction t <;> simp_all
    simpa [sel] using aux L
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nl
    have step : (fun x => (sel (a::l) x).toNat) =
        fun x => hit x a + (sel l x).toNat := by
      funext x
      by_cases e : x = a
      · subst x; simp [sel,ha]
      · simp [sel,hit_ne e,e]
    rw [step,sum_linear,select_sum _ nd,ih hl,sum_cons]

theorem load_le {g : Net} {L : List V} (c : Frame g L) (x : V) : load g x ≤ 2 * deg g x := by
  have aux (l : Net) (h : ∀ e ∈ l, e.w ≤ 2) : load l x ≤ 2 * deg l x := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons e l ih =>
      have a := Nat.mul_le_mul_left (hit x e.u + hit x e.v) (h e List.mem_cons_self)
      specialize ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
      rw [load_cons,deg_cons]; omega
  exact aux g c.legal

/-- Testing only a few vertices is enough to rule out two leaves on one branch. -/
theorem window {g : Net} {L l : List V} (c : Frame g L) (nd : l.Nodup)
    (ne : sum l (fun x => (sel L x).toNat) + sum l (load g) ≤ 12)
    (inB : sum l (fun x => (sel L x).toNat) ≤ 2)
    (sz : sum l (load g) ≤ 8)
    (cutB : cut g (sel l) ≤ 5) :
    sum l (fun x => (sel L x).toNat) + touch g (sel l) ≤ cut g (sel l) := by
  obtain ⟨d,b,t,h⟩ := balances c.legal nd
  have s := c.safe (sel l)
  rw [leafSum L l c.nd nd] at s
  specialize s (by omega)
  omega

theorem frame_end {g : Net} {x y : V} {L : List V} (c : Frame (⟨x,y,0⟩::g) L)
    (hx : x ∈ L) : y ∉ L ∧ deg (⟨x,y,0⟩::g) y = 3 := by
  have a := (c.terminal x hx).1
  have e : x ≠ y := by intro h; subst y; simp at a; omega
  have ny : y ∉ L := by
    intro hy
    have b := c.terminal y hy
    have h := c.terminal x hx
    have l : [x,y].Nodup := by simp [e]
    have k : 1 ≤ inner (⟨x,y,0⟩::g) (sel [x,y]) := by simp [inner,sel]
    have d := (balances c.legal l).1
    rw [sum_cons,sum_cons,h.1,b.1,sum_nil] at d
    have z := window c l
    simp only [sum_cons,sum_nil,h.2,b.2] at z
    have m : sel L x = true := by simp [sel,hx]
    have n : sel L y = true := by simp [sel,hy]
    rw [m,n] at z
    specialize z (by decide) (by decide) (by decide) (by omega)
    simp only [Bool.toNat_true] at z
    omega
  exact ⟨ny,(c.rest y ny).resolve_left (by simp)⟩

theorem cannot_share {g : Net} {x y a : V} {L : List V} (w : Nat)
    (c : Frame (⟨x,y,0⟩::⟨y,a,w⟩::g) L) (hx : x ∈ L) : a ∉ L := by
  intro ha
  obtain ⟨ny,dy⟩ := frame_end c hx
  have xy : x ≠ y := by intro h; subst x; contradiction
  have ya : y ≠ a := by intro h; subst a; contradiction
  have u := c.terminal x hx
  have v := c.terminal a ha
  have xa : x ≠ a := by
    intro h; subst a
    have := u.1
    simp only [deg_cons,hit_self] at this
    omega
  have l : [x,y,a].Nodup := by simp [xy,ya,xa]
  have k : 2 ≤ inner (⟨x,y,0⟩::⟨y,a,w⟩::g) (sel [x,y,a]) := by
    simp only [inner,sum_cons]
    have mx : sel [x,y,a] x = true := by simp [sel]
    have my : sel [x,y,a] y = true := by simp [sel]
    have ma : sel [x,y,a] a = true := by simp [sel]
    rw [mx,my,ma]; simp; omega
  have d := (balances c.legal l).1
  rw [sum_cons,sum_cons,sum_cons,u.1,v.1,dy,sum_nil] at d
  have b := load_le c y
  have z := window c l
  simp only [sum_cons,sum_nil,u.2,v.2] at z
  have m : sel L x = true := by simp [sel,hx]
  have n : sel L y = false := by simp [sel,ny]
  have p : sel L a = true := by simp [sel,ha]
  rw [m,n,p] at z
  simp only [Bool.toNat_true,Bool.toNat_false] at z
  specialize z (by omega) (by decide) (by omega) (by omega)
  omega

end Bound
