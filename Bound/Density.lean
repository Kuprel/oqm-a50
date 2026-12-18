import Bound.Core

namespace Bound

theorem loop_budget {g : Net} (c : Core g) {x : V} {p : Port}
    (h : p ∈ ports g x) (eq : x = p.1) : load g x ≤ 1+p.2 := by
  obtain ⟨e,he,k⟩ := List.mem_flatMap.mp h
  have hp : e.u = x ∧ e.v = x ∧ e.w = p.2 := by
    rcases List.mem_append.mp k with a|a <;> split at a <;> simp at a <;>
      subst p <;> simp_all
  have b := single c x
  unfold twice at b
  rw [sum_perm (List.perm_cons_erase he),sum_cons] at b
  have z : sel [x] x = true := by simp [sel]
  rw [hp.1,hp.2.1,hp.2.2,z] at b
  simp only [Bool.and_self,if_true] at b
  omega

def gain (g : Net) (p : Port) := load g p.1 - p.2

theorem two {g : Net} (c : Core g) {x : V} {a b d : Port}
    (h : (ports g x).Perm [a,b,d]) : load g x + gain g a ≤ 4 := by
  have l := single_le c x
  have r := single_le c a.1
  by_cases e : x = a.1
  · have m := loop_budget c (h.mem_iff.mpr (by simp)) e
    unfold gain
    rw [← e]; omega
  have k (w : Nat → Nat) := port_bonus g w (sel [x,a.1]) x (by simp [sel])
  have j := k (fun _ => 1)
  have m := k (fun i => 2-i)
  rw [sum_perm h,sum_cons] at j m
  have ha (w : Nat → Nat) : benefit w (sel [x,a.1]) x a = w a.2 := by simp [benefit,sel,e]
  rw [ha] at j m
  change 1 + _ ≤ inner _ _ at j
  change 2-a.2 + _ ≤ twice _ _ at m
  have dx := c.le x
  have da := c.le a.1
  have t := budget c (l:=[x,a.1]) (by simp [e]) (by simp;omega) (by simp only [sum_cons,sum_nil];omega)
  simp only [sum_cons,sum_nil] at t
  unfold gain
  omega

theorem three {g : Net} (c : Core g) {x : V} {a b d : Port}
    (h : (ports g x).Perm [a,b,d]) : load g x + gain g a + gain g b ≤ 5 := by
  have l := single_le c x
  have ra := single_le c a.1
  have rb := single_le c b.1
  have ta := two c h
  have tb := two c (h.trans (List.Perm.swap _ _ _))
  by_cases ea : x = a.1
  · have m := loop_budget c (h.mem_iff.mpr (by simp)) ea
    unfold gain at *
    rw [← ea]; omega
  by_cases eb : x = b.1
  · have m := loop_budget c (h.mem_iff.mpr (by simp)) eb
    unfold gain at *
    rw [← eb]; omega
  let L := if a.1 = b.1 then [x,a.1] else [x,a.1,b.1]
  have nd : L.Nodup := by unfold L; split <;> simp_all
  have k (w : Nat → Nat) := port_bonus g w (sel L) x (by simp [sel,L]; split <;> simp)
  have j := k (fun _ => 1)
  have m := k (fun i => 2-i)
  rw [sum_perm h,sum_cons,sum_cons] at j m
  have ha (w : Nat → Nat) : benefit w (sel L) x a = w a.2 := by
    unfold L; split <;> simp [benefit,sel,ea]
  have hb (w : Nat → Nat) : benefit w (sel L) x b = w b.2 := by
    unfold L; split <;> simp_all [benefit,sel]
  rw [ha,hb] at j m
  change 1 + (1 + _) ≤ inner _ _ at j
  change 2-a.2 + (2-b.2+_) ≤ twice _ _ at m
  have dx := c.le x
  have da := c.le a.1
  have db := c.le b.1
  have ds : sum L (deg g) ≤ 9 := by unfold L; split <;> simp only [sum_cons,sum_nil] <;> omega
  have ls : sum L (load g) ≤ 9 := by unfold L; split <;> simp only [sum_cons,sum_nil] <;> omega
  have t := budget c nd (by omega) (by omega)
  unfold gain at *
  by_cases eq : a.1 = b.1
  · simp only [L,if_pos eq,sum_cons,sum_nil] at t m
    rw [← eq] at rb tb ⊢
    omega
  · simp only [L,if_neg eq,sum_cons,sum_nil] at t m
    omega

def incoming (g : Net) (_ : V) (p : Port) := 3*p.2 + (gain g p-1)
def outgoing (g : Net) (x : V) (p : Port) := 2 + (load g x - p.2 - 1)

/-- Every trivalent vertex accepts at most its allowance and its outgoing charge.
A port sends one unit for each attachment above one on the other two ports. -/
theorem local_bound {g : Net} (c : Core g) (x : V) :
    sum (ports g x) (incoming g x) ≤ sum (ports g x) (outgoing g x) := by
  have len := port_deg g x
  rcases c.cubic x with z|z
  · rw [List.eq_nil_of_length_eq_zero (len.trans z)]; exact Nat.le_refl _
  have ex : ∃ a b d, ports g x = [a,b,d] := by
    rw [z] at len
    generalize ports g x = l at *
    cases l with
    | nil => simp at len
    | cons a t =>
      cases t with
      | nil => simp at len
      | cons b t =>
        cases t with
        | nil => simp at len
        | cons d t =>
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len;omega)
          exact ⟨a,b,d,by rw [ht]⟩
  obtain ⟨a,b,d,h⟩ := ex
  have p : (ports g x).Perm [a,b,d] := by rw [h]
  have q := p.trans (List.perm_append_comm (l₁:=[a]) (l₂:=[b,d]))
  have r := q.trans (List.perm_append_comm (l₁:=[b]) (l₂:=[d,a]))
  have ha := two c p
  have hb := two c q
  have hd := two c r
  have ab := three c p
  have bd := three c q
  have da := three c r
  have le := single_le c x
  have hs := port_load g x
  rw [h] at hs ⊢
  simp only [sum_cons,sum_nil,incoming,outgoing] at hs ⊢
  clear p q r h
  by_cases eq : load g x = 3
  · omega
  · by_cases e : load g x = 2
    · omega
    · by_cases z : load g x = 1 <;> omega

theorem exchange (l : List V) (g : Net) (k : V → Port → Nat)
    (nd : l.Nodup) (hp : ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l) :
    sum l (fun x => sum (ports g x) (k x)) =
    sum g (fun e => k e.u (e.v,e.w) + k e.v (e.u,e.w)) := by
  have pick (x : V) (f : V → Nat) (h : x ∈ l) : sum l (fun i => hit i x * f i) = f x := by
    rw [sum_perm (List.perm_cons_erase h),sum_cons,hit_self,Nat.one_mul]
    have z : ∀ u : List V, x ∉ u → sum u (fun i => hit i x * f i) = 0 := by
      intro u hu
      induction u with
      | nil => rfl
      | cons a u ih =>
        have ne : a ≠ x := fun e => hu (List.mem_cons.mpr (.inl e.symm))
        have nh : x ∉ u := fun e => hu (List.mem_cons_of_mem _ e)
        rw [sum_cons,hit_ne ne,ih nh,Nat.zero_mul,Nat.add_zero]
    rw [z _ (nd.not_mem_erase (a:=x)),Nat.add_zero]
  induction g with
  | nil =>
    have zero : ∀ u : List V, sum u (fun _ => 0) = 0 := by
      intro u; induction u <;> simp_all
    exact zero l
  | cons e g ih =>
    have y (x : V) : sum (ports (e::g) x) (k x) =
        (hit x e.u * k x (e.v,e.w) + hit x e.v * k x (e.u,e.w)) + sum (ports g x) (k x) := by
      rw [ports_add,ports_add g,sum_cons]
    have h := hp e List.mem_cons_self
    simp only [y]
    rw [sum_linear, sum_linear, pick _ _ h.1, pick _ _ h.2,
       ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)),sum_cons]

theorem vertices (g : Net) : ∃ l : List V, l.Nodup ∧ ∀ e ∈ g, e.u ∈ l ∧ e.v ∈ l := by
  induction g with
  | nil => exact ⟨[],by simp⟩
  | cons e g ih =>
    obtain ⟨l,nd,h⟩ := ih
    let add (x : V) (t : List V) := if x ∈ t then t else x::t
    have valid (x : V) (t : List V) (hnt : t.Nodup) : (add x t).Nodup := by
      unfold add; split <;> simp_all
    have mem (a x : V) (t : List V) : a ∈ add x t ↔ a = x ∨ a ∈ t := by
      unfold add; split <;> simp_all
    refine ⟨add e.u (add e.v l),valid _ _ (valid _ _ nd),?_⟩
    intro a ha
    rw [mem,mem,mem,mem]
    rcases List.mem_cons.mp ha with rfl|hh
    · simp
    · exact ⟨.inr (.inr (h _ hh).1),.inr (.inr (h _ hh).2)⟩

/-- The flow terms cancel when summed over both ends of every edge. -/
theorem density {g : Net} (c : Core g) : 3 * mass g ≤ 2 * g.length := by
  obtain ⟨l,nd,h⟩ := vertices g
  have d := sum_le (l:=l) (fun x _ => local_bound c x)
  rw [exchange l g (incoming g) nd h,exchange l g (outgoing g) nd h] at d
  have eq (t : Net) :
      sum t (fun e => incoming g e.u (e.v,e.w) + incoming g e.v (e.u,e.w)) + 4*t.length =
      sum t (fun e => outgoing g e.u (e.v,e.w) + outgoing g e.v (e.u,e.w)) + 6*mass t := by
    induction t with
    | nil => rfl
    | cons e t ih =>
      simp only [sum_cons,List.length_cons,mass_cons,incoming,outgoing,gain] at ih ⊢
      omega
  have := eq g
  omega

end Bound
