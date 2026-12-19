import lower37.Unit
namespace Bound.Short
abbrev Block := List V
abbrev Blocks := List Block
def Closed (a : Net) (u : Block) := ∀ e ∈ a, (e.u ∈ u ↔ e.v ∈ u)
def Tree (a : Net) (u : Block) :=
  Closed a u ∧ sum u (deg a) + 2 = 2*u.length ∧
    ∀ x ∈ u, 0 < deg a x ∨ u.length = 1

variable {l : Block} {a : Net} {u v : Block}

theorem app {α : Type} (a b : List α) (f : α → Nat) :
    sum (a++b) f = sum a f + sum b f := by simp [sum]

theorem Closed.join (s : Closed a u) (t : Closed a v) : Closed a (u++v) := by
  intro e he; simp [s e he,t e he]
theorem Closed.diff (s : Closed a l) (t : Closed a u) {r : Block}
    (p : (u++r).Perm l) (nd : l.Nodup) : Closed a r := by
  have dis := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.2
  have eq (x : V) : x ∈ r ↔ x ∈ l ∧ x ∉ u := by
    rw [← p.mem_iff,List.mem_append]; exact ⟨fun h => ⟨.inr h,fun h' => dis x h' x h rfl⟩,fun h => h.1.resolve_left h.2⟩
  intro e he; rw [eq,eq,s e he,t e he]

theorem closed_cut (s : Closed a u) : cut a (sel u) = 0 := by
  rw [← sum0 a]; apply sum_eq; intro e he
  simp [sel,diff,s _ he]

theorem excess (s : Closed a u) (nd : u.Nodup) (h : ∀ e ∈ a, e.w ≤ 2) :
    ∃ n, sum u (deg a) = 2*n := by
  have t := (balances h nd).1
  rw [closed_cut s,Nat.zero_add] at t
  exact ⟨_,t⟩

theorem component (nd : l.Nodup) (cl : Closed a l) (ne : l ≠ []) :
    ∃ u v : Block, (u++v).Perm l ∧ Closed a u ∧ u ≠ [] ∧
      2*u.length ≤ sum u (deg a) + 2 := by
  let P := fun f : Paint => (∀ x, f x = true → x ∈ l) ∧
    cut a f + 2*num l f ≤ sum l (fun x => if f x then deg a x else 0) + 2
  have ex : ∃ t, P t ∧ 0 < num l t := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    let t := addV (fun _ => false) x
    have eq : num l t = 1 := by
      rw [show t = _ from rfl, grow_count l nd hx _ rfl]; simp [num,sum0]
    have h := cost_grow (g:=a) (fun _ => false) x rfl
    have z : cut a (fun _ => false) = 0 := by simp [cut,diff,sum0]
    have m := single_term hx (fun j => if t j then deg a j else 0)
    have tx : t x = true := by simp [t,addV]
    rw [if_pos tx] at m
    refine ⟨t,⟨?_,?_⟩,by omega⟩
    · intro j hj; simp [t,addV] at hj; exact hj ▸ hx
    · change cut a t + _ ≤ _ at h; omega
  obtain ⟨t,ht,nt⟩ := ex
  obtain ⟨f,hf,mx⟩ := best P (num l) l.length ⟨t,ht⟩ (by
    intro f _
    have z := sum_le (l:=l) (g:=fun _ => 1) (f:=fun x => (f x).toNat)
      (fun x _ => by cases f x <;> decide)
    rw [constant_sum,Nat.one_mul] at z; exact z)
  have pos := Nat.lt_of_lt_of_le nt (mx t ht)
  have locked (x : V) (hx : x ∈ l) (z : f x = false) (p : Port) (hp : p ∈ ports a x) :
      f p.1 = false := by
    have step := grow_count l nd hx f z
    have c := cost_grow (g:=a) f x z
    have k := single_term hp (fun t => (f t.1).toNat)
    have d : sum l (fun i => if addV f x i then deg a i else 0) =
        sum l (fun i => if f i then deg a i else 0) + deg a x := by
      have h (i) : (if addV f x i then deg a i else 0) =
          (if f i then deg a i else 0) + deg a x * hit i x := by
        by_cases eq : i = x
        · subst i; simp [z,addV]
        · simp [addV,eq,hit_ne eq]
      simp only [h,linear,factor,select_sum l nd,sel,hx,decide_true,Bool.toNat_true,Nat.mul_one]
    cases e : f p.1 with
    | false => rfl
    | true =>
      simp only [e,Bool.toNat_true] at k
      have hh := hf.2
      have := mx (addV f x) ⟨by
        intro j hj; unfold addV at hj
        split at hj
        · subst j; assumption
        · exact hf.1 _ hj,by omega⟩
      omega
  have fc (e) (he : e ∈ a) : f e.u = f e.v := by
    cases x : f e.u <;> cases y : f e.v
    · rfl
    · exact (locked _ ((cl _ he).mpr (hf.1 _ y)) x (e.v,e.w)
        (List.mem_flatMap.mpr ⟨e,he,by simp⟩)).symm.trans y
    · exact x.symm.trans (locked _ ((cl _ he).mp (hf.1 _ x)) y (e.u,e.w)
        (List.mem_flatMap.mpr ⟨e,he,by simp⟩))
    · rfl
  have len : (l.filter f).length = num l f := by
    suffices ∀ m : Block, (m.filter f).length = num m f from this l
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => cases e : f x <;> simp [e,num] at ih ⊢ <;> omega
  have wt : sum (l.filter f) (deg a) = sum l (fun i => if f i then deg a i else 0) := by
    suffices ∀ m : Block, sum (m.filter f) (deg a) = sum m (fun i => if f i then deg a i else 0) from this l
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => cases e : f x <;> simp [e,ih]
  refine ⟨_,_,List.filter_append_perm f l,?_,?_,?_⟩
  · intro e he; simp [fc e he,cl e he]
  · intro h; rw [h] at len; simp at len; omega
  · have := hf.2; omega

theorem takeTree (nd : l.Nodup) (cl : Closed a l) (h : ∀ e ∈ a, e.w ≤ 2)
    (sur : sum l (deg a) < 2*l.length) :
    ∃ u v : Block, (u++v).Perm l ∧ Tree a u := by
  suffices ∀ n, ∀ r : Block, r.length = n → r.Nodup → Closed a r →
      sum r (deg a) < 2*r.length → ∃ u v : Block, (u++v).Perm r ∧ Tree a u from
    this _ l rfl nd cl sur
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r er nr cr s
    by_cases z : ∃ x ∈ r, deg a x = 0
    · obtain ⟨x,hx,eq⟩ := z
      refine ⟨[x],_,(List.perm_cons_erase hx).symm,?_,by simp [eq],by simp⟩
      intro e he
      obtain ⟨u,v⟩ := absent eq he
      simp [Ne.symm u,Ne.symm v]
    have ne : r ≠ [] := by intro eq; subst r; simp at s
    obtain ⟨u,v,p,t,nu,b⟩ := component nr cr ne
    have d := List.nodup_append.mp (p.nodup_iff.mpr nr)
    obtain ⟨k,hk⟩ := excess t d.1 h
    by_cases eq : sum u (deg a) + 2 = 2*u.length
    · exact ⟨_,_,p,t,eq,fun x hx => .inl (Nat.pos_of_ne_zero (fun zero =>
        z ⟨x,p.subset (List.mem_append_left _ hx),zero⟩))⟩
    have len := p.length_eq
    rw [List.length_append] at len
    have pos : 0 < u.length := by cases u <;> simp_all only [ne_eq,List.length_cons,Nat.zero_lt_succ,not_true_eq_false]
    rw [← sum_perm p,app] at s
    obtain ⟨w,y,q,tw⟩ := ih v.length (by omega) v rfl d.2.1 (cr.diff t p nr) (by omega)
    exact ⟨w,y++u,by
      rw [← List.append_assoc]
      exact (q.append_right u).trans (List.perm_append_comm.trans p),tw⟩

theorem partition (n : Nat) (nd : l.Nodup) (cl : Closed a l) (h : ∀ e ∈ a, e.w ≤ 2)
    (sur : sum l (deg a) + 2*(n+1) = 2*l.length) :
    ∃ t : Blocks, ∃ v : Block, (t.flatten++v).Perm l ∧ t.length = n ∧
      (∀ u ∈ t, Tree a u) ∧ Closed a v ∧ sum v (deg a) + 2 = 2*v.length := by
  induction n generalizing l with
  | zero => exact ⟨[],l,by simp,rfl,by simp,cl,sur⟩
  | succ n ih =>
    obtain ⟨u,v,p,t⟩ := takeTree nd cl h (by omega)
    have nv := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1
    have len := p.length_eq
    rw [List.length_append] at len
    rw [← sum_perm p,app] at sur
    have := t.2.1
    obtain ⟨w,y,q,fw,tw,cy,sy⟩ := ih nv (cl.diff t.1 p nd) (by omega)
    refine ⟨u::w,y,?_,by simp [fw],?_,cy,sy⟩
    · rw [List.flatten_cons,List.append_assoc]
      exact (q.append_left _).trans p
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hh
      · exact t
      · exact tw x hh

def zeros (g : Net) := g.filter (fun e => e.w == 0)
def ones (g : Net) := g.filter (fun e => !(e.w == 0))

theorem zero_deg (g : Net) (x : V) : deg (zeros g) x = plainEnds g x := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    by_cases w : e.w = 0 <;> simp [zeros,plainEnds,w] at ih ⊢ <;> simp [ih]

theorem zero_perm (g : Net) : (zeros g ++ ones g).Perm g := List.filter_append_perm _ _

variable {g : Net}
theorem decompose (G : UnitGraph g l) :
    ∃ t : Blocks, ∃ v : Block, (t.flatten++v).Perm l ∧ t.length = 9 ∧
      (∀ u ∈ t, Tree (zeros g) u) ∧ Closed (zeros g) v ∧
      sum v (deg (zeros g)) + 2 = 2*v.length := by
  have cl : Closed (zeros g) l := by
    intro e he
    have := G.ends _ (List.mem_filter.mp he).1
    exact iff_of_true this.1 this.2
  have z (e) (he : e ∈ zeros g) : e.w = 0 := by simpa using (List.mem_filter.mp he).2
  apply partition 9 G.nd cl (fun e he => by rw [z e he]; decide)
  have w : (ones g).length = 23 := by
    have wt := G.wt
    unfold mass at wt
    rw [← sum_perm (zero_perm g),app,sum_eq (g:=fun _ => 0) z, sum0] at wt
    have q (e) (he : e ∈ ones g) : e.w = 1 := by
      obtain ⟨mem,hw⟩ := List.mem_filter.mp he
      have := G.units e mem
      simp at hw; omega
    rw [sum_eq (g:=fun _ => 1) q,constant_sum] at wt; omega
  have nd : sum l (deg (zeros g)) = 2*(zeros g).length := by
    have eq := exchange l (zeros g) (fun _ _ => 1) G.nd
      (fun e he => G.ends _ (List.mem_filter.mp he).1)
    simp only [constant_sum,port_deg,Nat.one_mul] at eq
    exact eq
  have h := (zero_perm g).length_eq
  rw [List.length_append] at h
  have := G.count; omega

end Bound.Short
#print axioms Bound.Short.decompose
