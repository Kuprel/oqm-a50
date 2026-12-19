import Bound.Stars

/-! Four vertices joined by three specified edges and meeting seven terminals.
A second such set cannot branch away after four terminals in common. -/
namespace Bound
variable {g : Net} {x : V} {a b z m n : Port}

theorem port_load_le (h : a ∈ ports g x) : a.2 ≤ load g a.1 := by
  obtain ⟨e,he,k⟩ := List.mem_flatMap.mp h
  unfold load
  rw [sum_perm (List.perm_cons_erase he),sum_cons]
  rcases List.mem_append.mp k with u|u <;> split at u <;> simp at u <;>
    subst a <;> simp [Nat.add_mul] <;> omega

theorem touch_step {s : List V} (p : a ∈ ports g x) (h : x ∈ s) :
    touch g (sel (a.1::s)) ≤ touch g (sel s) + gain g a := by
  have le : ∀ t : Net, touch t (sel (a.1::s)) ≤ touch t (sel s) + load t a.1 := by
    intro t
    induction t with
    | nil => exact Nat.le_refl _
    | cons e l ih =>
      rw [touch_cons,touch_cons,load_cons]
      have eq (v : V) : sel (a.1::s) v = (decide (a.1 = v) || sel s v) := by
        simp [sel,eq_comm]
      rw [eq,eq]
      unfold hit
      cases decide (a.1 = e.u) <;> cases decide (a.1 = e.v) <;>
        simp only [Bool.true_or,Bool.or_true,Bool.false_or,Bool.toNat_true,
          Bool.toNat_false,if_true,Nat.zero_add,Nat.one_mul,Nat.zero_mul] <;> omega
  obtain ⟨e,he,k⟩ := List.mem_flatMap.mp p
  have t := samePerm (List.perm_cons_erase he)
  unfold gain
  rw [t.t,t.l,touch_cons,touch_cons,load_cons]
  have hx : sel s x = true := by simp [sel,h]
  have hn : sel (a.1::s) x = true := by simp [sel,h]
  have j := le (g.erase e)
  rcases List.mem_append.mp k with u|u <;> split at u <;> simp at u <;>
    subst a <;> subst x <;> simp only [hx,hn,Bool.true_or,Bool.or_true,if_true,hit_self,Nat.add_mul,
      Nat.one_mul] at j ⊢ <;> omega

def Tight (g : Net) (l : List V) : Prop :=
  touch g (sel l) = 7 ∧ cut g (sel l) = 6 ∧ inner g (sel l) = 3

theorem tight_four {s : List V} {i j k : Nat} (c : Core g) (nd : s.Nodup)
    (sz : s.length = 4) (tot : sum s (load g) = 7+i+j+k)
    (edges : ∀ f, f i + f j + f k ≤ cost g f (sel s)) : Tight g s := by
  have ub (f : V → Nat) (le : ∀ y, f y ≤ 3) : sum s f ≤ 12 := by
    have a := sum_le (l:=s) (f:=f) (g:=fun _ => 3) (fun y _ => le y)
    have hc (l : List V) : sum l (fun _ => 3) = 3*l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [sum_cons,ih,List.length_cons]; omega
    rw [hc,sz] at a
    exact a
  have sl := ub _ (single_le c)
  have sd := ub _ c.le
  have h : 1+1+1 ≤ inner g (sel s) := edges (fun _ => 1)
  have p : 2-i+(2-j)+(2-k) ≤ twice g (sel s) := edges (fun u => 2-u)
  have w : i+j+k ≤ inside g (sel s) := edges id
  obtain ⟨b,d,t,_⟩ := balances c.maxW nd
  have cut6 : 6 ≤ cut g (sel s) := by
    by_cases hh : 6 ≤ cut g (sel s)
    · exact hh
    have := budget c nd (by omega) (by omega)
    omega
  unfold Tight
  omega

theorem path_cost (h : (ports g x).Perm [a,b,z])
    (hb : (ports g b.1).Perm [(x,b.2),m,n]) (xa : x ≠ a.1) (xb : x ≠ b.1)
    (xm : x ≠ m.1) (bm : b.1 ≠ m.1)
    (k : Nat → Nat) {l : List V} (hx : x ∈ l) (ha : a.1 ∈ l) (hi : b.1 ∈ l)
    (hm : m.1 ∈ l) :
    k a.2 + k b.2 + k m.2 + benefit k (sel l) x z ≤ cost g k (sel l) := by
  have p := pairBonus g k (sel l) x b.1 xb (by simp [sel,hx]) (by simp [sel,hi])
  rw [sum_perm h,sum_perm hb] at p
  simp only [sum_cons,sum_nil] at p
  rw [show benefit k (sel l) x a = k a.2 by simp [benefit,sel,xa,ha],
      show benefit k (sel l) x b = k b.2 by simp [benefit,sel,xb,hi],
      show later k (sel l) x b.1 m = k m.2 by simp [later,sel,xm,bm,hm]] at p
  omega

/-- A path with gains 2, 3-d, 2 (starting at the central load d) gives
a tight four-set. The unused port at the center must leave this set. -/
theorem tight_path (c : Core g) (h : (ports g x).Perm [a,b,z])
    (ag : gain g a = 2) (bg : load g x + gain g b = 3)
    (ld : load g x ≤ 2) (low : b.2 < load g x) (lowz : z.2 < load g x) (hi : High g x b) :
    ∃ l : List V, l.Nodup ∧ l.length = 4 ∧ Tight g l ∧
      x ∈ l ∧ a.1 ∈ l ∧ b.1 ∈ l ∧ z.1 ∉ l ∧
      4 ≤ touch g (sel [a.1,x]) + (2-load g x) ∧
      5 ≤ touch g (sel [b.1,a.1,x]) := by
  obtain ⟨m,n,hb,mg⟩ := hi
  have xa := noLoop_of_high_gain c (h.mem_iff.mpr (by simp : a ∈ [a,b,z])) (by omega)
  have nd := initialDistinct c h xa ag low
  have xb : x ≠ b.1 := by simp at nd; exact nd.1.2
  have bm := noLoop_of_high_gain c (hb.mem_iff.mpr (by simp : m ∈ [(x,b.2),m,n])) mg
  have bm2 : gain g m = 2 := by
    have u := three c hb
    simp only [gain] at u bg mg ⊢
    omega
  have bg' : 0 < gain g b := by
    have := three c h
    omega
  have xm : x ≠ m.1 := by
    have hn := initialDistinct c (swapLast (rotate hb)) bm bm2
      (by unfold gain at bg'; exact Nat.lt_of_sub_pos bg')
    simp at hn
    exact Ne.symm hn.2
  have total : load g x + load g a.1 + load g b.1 + load g m.1 = 7+a.2+b.2+m.2 := by
    unfold gain at *
    omega
  have pc := path_cost h hb xa xb xm bm
  have ma : m.1 ≠ a.1 := by
    intro eq
    have lo (k : Nat → Nat) := pc k (l:=[x,a.1,b.1]) (by simp) (by simp) (by simp) (by simp [eq])
    have j : 1+1+1+_ ≤ inner g (sel [x,a.1,b.1]) := lo (fun _ => 1)
    have t : 2-a.2+(2-b.2)+(2-m.2)+_ ≤ twice g (sel [x,a.1,b.1]) := lo (fun v => 2-v)
    have dx := c.le x
    have da := c.le a.1
    have db := c.le b.1
    have sa := single_le c a.1
    have sb := single_le c b.1
    have sx := single_le c x
    rw [eq] at total
    have := budget c nd (by simp only [sum_cons,sum_nil];omega)
      (by simp only [sum_cons,sum_nil];omega)
    simp only [sum_cons,sum_nil] at this
    omega
  let l := [m.1,b.1,a.1,x]
  have hl : l.Nodup := by simp [l,ma,Ne.symm bm,Ne.symm xm,Ne.symm xb,Ne.symm xa]
                          <;> simp at nd <;> grind
  have lo (k : Nat → Nat) := pc k (l:=l) (by simp [l]) (by simp [l]) (by simp [l]) (by simp [l])
  have t : Tight g l :=
    tight_four (i:=a.2) (j:=b.2) (k:=m.2) c hl rfl
      (by simp only [l,sum_cons,sum_nil];omega) (fun k => by have := lo k;omega)
  have zout : z.1 ∉ l := by
    intro mem
    have ne : x ≠ z.1 := by
      have nn := initialDistinct c (swapLast h) xa ag lowz
      simp at nn
      exact nn.1.2
    have o : 1+1+1+benefit (fun _ => 1) (sel l) x z ≤ inner g (sel l) := lo (fun _ => 1)
    rw [show benefit (fun _ => 1) (sel l) x z = 1 by simp [benefit,ne,sel,mem], t.2.2] at o
    contradiction
  have step1 := touch_step (s:=[a.1,x]) (h.mem_iff.mpr (by simp : b ∈ [a,b,z])) (by simp)
  have step2 := touch_step (s:=[b.1,a.1,x]) (hb.mem_iff.mpr (by simp : m ∈ [(x,b.2),m,n])) (by simp)
  change touch g (sel l) ≤ _ at step2
  rw [t.1] at step2
  exact ⟨l,hl,rfl,t,by simp [l],by simp [l],by simp [l],zout,by omega,by omega⟩

theorem limit_two (c : Core g) (r : Rigid g []) (h : (ports g x).Perm [a,b,z])
    (d : load g x = 2) (ag : gain g a = 2) (bg : gain g b = 1) (zg : gain g z = 1)
    (low : b.2 < 2) (lowz : z.2 < 2) (hb : High g x b) (hz : High g x z) : False := by
  obtain ⟨l,_,_,tl,xl,al,_,zl,w,_⟩ := tight_path c h ag (by omega) (by omega)
    (by omega) (by omega) hb
  obtain ⟨u,nu,su,tu,xu,au,zu,_⟩ := tight_path c (swapLast h) ag (by omega)
    (by omega) (by omega) (by omega) hz
  have v := monotone_touch g (f:=sel [a.1,x]) (t:=cap (sel u) (sel l)) (by
    intro i hi
    simp only [sel,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [cap,sel,xu,xl,au,al])
  have sub := force_common c r nu su tu.1 tl.1 tu.2.1 tl.2.1 (by omega)
  exact zl (sub zu)

theorem limit_star (c : Core g) (r : Rigid g []) (h : (ports g x).Perm [a,b,z])
    (d : load g x = 1) (ag : gain g a = 2) (bg : gain g b = 2) (zg : gain g z = 2)
    (bw : b.2 = 0) (zw : z.2 = 0) (hb : High g x b) : False := by
  obtain ⟨l,_,_,tl,xl,al,bl,zl,_,w⟩ := tight_path c h ag (by omega) (by omega)
    (by omega) (by omega) hb
  have xa := noLoop_of_high_gain c (h.mem_iff.mpr (by simp : a ∈ [a,b,z])) (by omega)
  have xb := noLoop_of_high_gain c (h.mem_iff.mpr (by simp : b ∈ [a,b,z])) (by omega)
  have xz := noLoop_of_high_gain c (h.mem_iff.mpr (by simp : z ∈ [a,b,z])) (by omega)
  have ab := initialDistinct c h xa ag (by omega)
  have az := initialDistinct c (swapLast h) xa ag (by omega)
  have bz := initialDistinct c (rotate h) xb bg (by omega)
  let u := [x,a.1,b.1,z.1]
  have nd : u.Nodup := by simp [u] at *; grind
  have tu : Tight g u := by
    apply tight_four (i:=a.2) (j:=b.2) (k:=z.2) c nd rfl
    · simp only [u,sum_cons,sum_nil]
      unfold gain at ag bg zg
      omega
    intro k
    have p := port_bonus g k (sel u) x (by simp [sel,u])
    rw [sum_perm h] at p
    simp only [sum_cons,sum_nil] at p
    rw [show benefit k (sel u) x a = k a.2 by simp [benefit,sel,u,xa],
        show benefit k (sel u) x b = k b.2 by simp [benefit,sel,u,xb],
        show benefit k (sel u) x z = k z.2 by simp [benefit,sel,u,xz]] at p
    unfold cost; omega
  have v := monotone_touch g (f:=sel [b.1,a.1,x]) (t:=cap (sel u) (sel l)) (by
    intro i hi
    simp only [sel,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [cap,sel,u,xl,al,bl])
  have sub := force_common c r nd rfl tu.1 tl.1 tu.2.1 tl.2.1 (by omega)
  exact zl (sub (by simp [u]))

theorem limit_one (c : Core g) (r : Rigid g []) (h : (ports g x).Perm [a,b,z])
    (d : load g x = 1) (ag : gain g a = 2) (bg : gain g b = 2) (zg : gain g z = 2)
    (ha : High g x a) : False := by
  have w := weights h
  have aw : a.2 = 0 := by
    obtain ⟨u,v,p,k⟩ := ha
    have := two c (rotate p)
    unfold gain at ag
    omega
  by_cases zw : z.2 = 0
  · exact limit_star c r (h.trans (List.Perm.swap _ _ _)) d bg ag zg aw zw ha
  · exact limit_star c r (rotate (rotate h)) d zg ag bg aw (by omega) ha

end Bound
