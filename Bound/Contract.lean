import Bound.Reduce
namespace Bound

/-- A loop on a branch with a terminal would isolate that terminal. -/
theorem noLoop {g : Net} {x y : V} {L : List V} {s : Nat}
    (c : Frame (⟨x,y,0⟩::⟨y,y,s⟩::g) (x::L)) : False := by
  have hx : x ∈ x::L := by simp
  obtain ⟨ny,dy⟩ := frame_end c hx
  have dx := c.terminal x hx
  have xy : x ≠ y := by intro e; subst x; contradiction
  have l : [x,y].Nodup := by simp [xy]
  have k : 2 ≤ inner (⟨x,y,0⟩::⟨y,y,s⟩::g) (sel [x,y]) := by
    simp only [inner,sum_cons]
    have a : sel [x,y] x = true := by simp [sel]
    have b : sel [x,y] y = true := by simp [sel]
    rw [a,b]; simp; omega
  have d := (balances c.legal l).1
  rw [sum_cons,sum_cons,dx.1,dy,sum_nil] at d
  have b := load_le c y
  have z := window c l
  have m : sel (x::L) x = true := by simp [sel]
  have n : sel (x::L) y = false := by simp [sel,ny]
  simp only [sum_cons,sum_nil,dx.2,m,n,Bool.toNat_true,Bool.toNat_false] at z
  specialize z (by omega) (by decide) (by omega) (by omega)
  omega

abbrev branch (x y a b : V) (s t : Nat) (g : Net) : Net :=
  ⟨x,y,0⟩::⟨y,a,s⟩::⟨y,b,t⟩::g

theorem shape {g : Net} {x : V} {L : List V} (c : Frame g (x::L)) :
    ∃ y a b s t r, Same g (branch x y a b s t r) := by
  have hx : x ∈ x::L := by simp
  obtain ⟨y,r,w,e⟩ := extract (g:=g) (x:=x) (by have := (c.terminal x hx).1; omega)
  have z := ((e.move c).terminal x hx).2
  rw [load_cons,hit_self] at z
  change (1 + hit x y) * w + load r x = 0 at z
  have : w = 0 := by
    have := Nat.mul_le_mul_right w (show 1 ≤ 1 + hit x y by omega)
    omega
  subst w
  obtain ⟨ny,dy⟩ := frame_end (e.move c) hx
  have ne : y ≠ x := by intro h; subst y; contradiction
  rw [deg_cons,hit_ne ne,hit_self] at dy
  obtain ⟨a,l,s,p⟩ := extract (g:=r) (x:=y) (by omega)
  have e' := e.trans (p.pre _)
  have na : y ≠ a := by
    intro eq; subst a
    exact noLoop (e'.move c)
  rw [p.d,deg_cons,hit_self,hit_ne na] at dy
  obtain ⟨b,u,t,q⟩ := extract (g:=l) (x:=y) (by omega)
  exact ⟨y,a,b,s,t,u,e'.trans ((q.pre _).pre _)⟩

/-- The colors at both removed vertices can be chosen together. The two choices
give consecutive intervals of possible selected output counts on a cut edge. -/
theorem compressSafe {x y a b : V} {s t : Nat} {g : Net} {L : List V}
    (c : Safe (branch x y a b s t g) (x::L))
    (ax : x ≠ a) (bx : x ≠ b) (ay : y ≠ a) (by' : y ≠ b)
    (dx : deg g x = 0) (dy : deg g y = 0) (nx : x ∉ L) (ny : y ∉ L) :
    Safe (⟨a,b,1+s+t⟩::g) L := by
  intro f h
  let paint (u : Bool) : Paint := fun v => if x = v ∨ y = v then u else f v
  have k (u : Bool) := c (paint u)
  have step (u : Bool) :
      u.toNat + sum L (fun z => (f z).toNat) +
        ((if u && f a then s else 0) + ((if u && f b then t else 0) + inside g f)) ≤ 6 →
      min (u.toNat + sum L (fun z => (f z).toNat) +
        ((if u || f a then s else 0) + ((if u || f b then t else 0) + touch g f))) 6 ≤
        diff u (f a) + (diff u (f b) + cut g f) := by
    have la : sum L (fun z => (paint u z).toNat) = sum L (fun z => (f z).toNat) := by
      apply sum_eq; intro z hz
      have xz : x ≠ z := by intro e; subst z; contradiction
      have yz : y ≠ z := by intro e; subst z; contradiction
      simp [paint,xz,yz]
    obtain ⟨co,ii,tt⟩ := agree (g:=g) (f:=paint u) (t:=f) (by
      intro z hz
      have xz : x ≠ z := by intro e; subst z; omega
      have yz : y ≠ z := by intro e; subst z; omega
      simp [paint,xz,yz])
    have px : paint u x = u := by simp [paint]
    have py : paint u y = u := by simp [paint]
    have pa : paint u a = f a := by simp [paint,ax,ay]
    have pb : paint u b = f b := by simp [paint,bx,by']
    have du : diff u u = 0 := by simp [diff]
    specialize k u
    simp only [branch,sum_cons,inside_cons,touch_cons,cut_cons,la,co,ii,tt,px,py,pa,pb,
      ite_self,du,Nat.zero_add] at k
    exact k
  have k0 := step false
  have k1 := step true
  rw [inside_cons] at h
  rw [touch_cons,cut_cons]
  have lt : inside g f ≤ touch g f := by
    apply sum_le; intro e _
    cases f e.u <;> cases f e.v <;> simp
  cases ha : f a <;> cases hb : f b <;>
    simp [ha,hb,diff] at k0 k1 h ⊢ <;> omega

theorem squeeze {x y a b : V} {s t : Nat} {g : Net} {L : List V}
    (c : Frame (branch x y a b s t g) (x::L)) :
    Frame (⟨a,b,1+s+t⟩::g) L := by
  have hx : x ∈ x::L := by simp
  obtain ⟨ny,dy⟩ := frame_end c hx
  obtain ⟨nx,nd⟩ := List.nodup_cons.mp c.nd
  have ny' : y ∉ L := fun h => ny (List.mem_cons_of_mem _ h)
  have na := cannot_share s c hx
  have nb := cannot_share t ((samePerm ((List.Perm.swap _ _ _).cons _)).move c) hx
  have xa : x ≠ a := by intro eq; subst a; contradiction
  have xb : x ≠ b := by intro eq; subst b; contradiction
  have xy : x ≠ y := by intro eq; subst y; contradiction
  have dx := (c.terminal x hx).1
  simp only [branch,deg_cons,hit_self] at dy dx
  have gy : deg g y = 0 := by omega
  have gx : deg g x = 0 := by omega
  have ya : y ≠ a := by intro eq; subst a; simp only [hit_self] at dy; omega
  have yb : y ≠ b := by intro eq; subst b; simp only [hit_self] at dy; omega
  have ne (v : V) (h : v ∈ L) : v ≠ a ∧ v ≠ b ∧ v ≠ x ∧ v ≠ y := by
    have h' : v ∈ x::L := List.mem_cons_of_mem _ h
    repeat' apply And.intro
    all_goals intro e; subst v; contradiction
  refine ⟨nd,?_,?_,?_,compressSafe c.safe xa xb ya yb gx gy nx ny'⟩
  · have d := (c.terminal x hx).1
    have k := load_le c y
    have m := window c (l:=[x,y]) (by simp [xy])
    have q : 1 ≤ inner (branch x y a b s t g) (sel [x,y]) := by
      simp [branch,inner,sel]
    have h := (balances c.legal (l:=[x,y]) (by simp [xy])).1
    have f := (frame_end c hx).2
    rw [sum_cons,sum_cons,d,f,sum_nil] at h
    have n : sel (x::L) y = false := by simp [sel,ny]
    have z : sel (x::L) x = true := by simp [sel]
    simp only [sum_cons,sum_nil,z,n,Bool.toNat_true,Bool.toNat_false,(c.terminal x hx).2] at m
    rw [f] at k
    specialize m (by omega) (by decide) (by omega) (by omega)
    have v : sel [x,y] y = true := by simp [sel]
    unfold branch at h q
    simp only [branch,touch_cons,v,Bool.true_or,if_true,ite_self] at m
    intro e he
    rcases List.mem_cons.mp he with eq|h'
    · subst e; dsimp; omega
    · exact c.legal _ (by simp [branch,h'])
  · intro v h
    obtain ⟨va,vb,vx,vy⟩ := ne v h
    have k := c.terminal v (List.mem_cons_of_mem _ h)
    simpa [branch,hit_ne va,hit_ne vb,hit_ne vx,hit_ne vy] using k
  · intro v nv
    by_cases vx : v = x
    · subst v; simp [hit_ne xa,hit_ne xb,gx]
    by_cases vy : v = y
    · subst v; simp [hit_ne ya,hit_ne yb,gy]
    have k := c.rest v (by simp [vx,nv])
    simp only [branch,deg_cons,hit_ne vx,hit_ne vy] at k ⊢
    omega

theorem compress {g : Net} {L : List V} (c : Frame g L) :
    3 * (mass g + L.length) + 4*L.length ≤ 2 * g.length := by
  induction L generalizing g with
  | nil =>
    have e : Core g := ⟨c.legal,fun x => c.rest x (by simp),c.safe⟩
    simpa using density e
  | cons x L ih =>
    obtain ⟨y,a,b,s,t,r,h⟩ := shape c
    have k := ih (squeeze (h.move c))
    rw [h.wt,h.size]
    simp only [branch,mass_cons,List.length_cons] at k ⊢
    omega

end Bound
