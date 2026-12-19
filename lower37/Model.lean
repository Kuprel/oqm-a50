import lower37.Coordinates
namespace Bound.Short
open Check
variable {g : Net} {l : Block} {u p : Slots} {ex : Nat → Nat} {x : Values}

theorem shrink {a b c d : Block} (nd : (a++b).Nodup) (ac : c ⊆ a) (bd : d ⊆ b)
    (nc : c.Nodup) (nd' : d.Nodup) : (c++d).Nodup :=
  List.nodup_append.mpr ⟨nc,nd',fun x hx y hy => (List.nodup_append.mp nd).2.2 x (ac hx) y (bd hy)⟩

theorem selected (B : Board g l u p ex) {s t : List Nat} (ok : legal s t) :
    (collect u s ++ collect p t).Nodup := by
  obtain ⟨ns,hs,_,nt,ht⟩ := ok
  have all : (s ++ t.map (· / 2)).Nodup := by
    refine List.nodup_append.mpr ⟨ns,nt,?_⟩
    intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact (ht i hi).2 (eq ▸ ha)
  have sub (i) (h : i ∈ s ++ t.map (· / 2)) : i < 10 := by
    rcases List.mem_append.mp h with j|j
    · exact hs i j
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp j
    have := (ht k hk).1; omega
  have n := nodup_collect (B.whole.nodup_iff.mpr B.G.nd) all sub
  rw [collect_app] at n
  have part (r : List Nat) (k : ∀ i ∈ r, i < 20) (h : (collect u (r.map (· / 2))).Nodup) :
      collect p r ⊆ collect u (r.map (· / 2)) ∧ (collect p r).Nodup := by
    induction r with
    | nil => exact ⟨fun _ h => h,by simp [collect]⟩
    | cons i r ih =>
      rw [List.map_cons,show collect u (i/2::r.map (· / 2)) = u (i/2) ++ collect u (r.map (· / 2)) by simp [collect]] at h
      rw [show collect p (i::r) = p i ++ collect p r by simp [collect]]
      have z := B.part (k i List.mem_cons_self)
      obtain ⟨a,b⟩ := ih (fun j hj => k _ (List.mem_cons_of_mem _ hj)) (List.nodup_append.mp h).2.1
      refine ⟨?_,shrink h z.1 a z.2.1 b⟩
      intro j hj; rw [List.mem_append] at hj
      rw [List.map_cons,show collect u (i/2::r.map (· / 2)) = u (i/2) ++ collect u (r.map (· / 2)) by simp [collect],List.mem_append]
      exact hj.imp (fun h => z.1 h) (fun h => a h)
  obtain ⟨b,c⟩ := part t (fun _ h => (ht _ h).1) (List.nodup_append.mp n).2.1
  exact shrink n (fun _ h => h) b (List.nodup_append.mp n).1 c

theorem closed_collect (B : Board g l u p ex) (s : List Nat) (h : ∀ i ∈ s, i < 10) :
    Closed (zeros g) (collect u s) := by
  induction s with
  | nil => intro e _; simp [collect]
  | cons i s ih =>
    rw [show collect u (i::s) = u i ++ collect u s by simp [collect]]
    exact (B.closed i (h _ List.mem_cons_self)).join (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem extraCost (B : Board g l u p ex) {s t : List Nat} (ok : legal s t) :
    cut (zeros g) (sel (collect u s ++ collect p t)) ≤ t.length ∧
    degree g (collect u s ++ collect p t) + cut (zeros g) (sel (collect u s ++ collect p t))
      ≤ sum s (fun i => degree g (u i)) + 3*t.length := by
  let a := collect u s
  let b := collect p t
  have ns := (List.nodup_append.mp (selected B ok)).2.1
  have le : cut (zeros g) (sel (a++b)) ≤ cut (zeros g) (sel b) := by
    apply sum_le; intro e he
    have h : e.u ∈ a ↔ e.v ∈ a := closed_collect B s ok.2.1 e he
    by_cases k : e.v ∈ a
    · simp [sel,h,k,diff]
    · simp [sel,h,k]
  have bnd := cutCost (zeros g) b ns (fun e he => by
    exact Nat.le_trans (B.G.units _ (List.mem_filter.mp he).1) (by decide))
  have one : sum b (deg (zeros g)) ≤ t.length := by
    rw [collect_sum]
    have h := sum_le (l:=t) (g:=fun _ => 1) (f:=fun i => sum (p i) (deg (zeros g)))
      (fun i hi => (B.part (ok.2.2.2.2 i hi).1).2.2.1)
    rwa [constant_sum,Nat.one_mul] at h
  have three : sum b (deg g) ≤ 3*t.length := by
    rw [collect_sum]
    have h := sum_le (l:=t) (g:=fun _ => 3) (f:=fun i => sum (p i) (deg g))
      (fun i hi => (B.part (ok.2.2.2.2 i hi).1).2.2.2.1)
    rwa [constant_sum] at h
  have h := amount_add g b
  have e : degree g (a++b) = sum s (fun i => degree g (u i)) + degree g b := by
    unfold degree; rw [app,collect_sum]
  change cut _ (sel (a++b)) ≤ _ ∧ degree g (a++b) + cut _ (sel (a++b)) ≤ _
  omega

theorem boardCuts (B : Board g l u p ex) (C : Coordinates g u p ex x)
    (s t : List Nat) (ok : legal s t) (sm : volume x s t ≤ 23) :
    (t = [] → 0 < Check.inner x s t → 8 ≤ volume x s t) ∧
    (2*(t.length+2) ≤ Check.inner x s t → Check.inner x s t + 9 ≤ volume x s t) := by
  have a : Check.total s (fun i => Check.total s (ends x i)) = link g (collect u s) (collect u s) := by
    rw [link_collect]; apply sum_eq; intro i hi
    rw [collect_link]; apply sum_eq; intro j hj; exact C.a i j (ok.2.1 i hi) (ok.2.1 j hj)
  have b : Check.total t (fun i => Check.total s (port x i)) = link g (collect p t) (collect u s) := by
    rw [link_collect]; apply sum_eq; intro i hi
    rw [collect_link]; apply sum_eq; intro j hj
    exact C.c i j (ok.2.2.2.2 i hi).1 (ok.2.1 j hj)
  have ineq : Check.inner x s t ≤ link g (collect u s ++ collect p t) (collect u s ++ collect p t) := by
    rw [Check.inner,a,b,link_add,link_app,link_app,links g (collect u s) (collect p t)]
    omega
  obtain ⟨n,v⟩ := extraCost B ok
  have vol : volume x s t = sum s (fun i => degree g (u i)) + 3*t.length := by
    unfold volume; exact congrArg (· + 3*t.length) (sum_eq (l:=s) (fun i hi => C.d _ (ok.2.1 i hi)))
  have z := inequality B.G _ (selected B ok) _ _ _ sm ok.2.2.1 n (vol.symm ▸ v) ineq
  exact ⟨fun h => z.1 (by simp [h]),z.2⟩

theorem model (B : Board g l u p ex) (C : Coordinates g u p ex x) : Check.Model x := by
  have cheap (i : Nat) (hi : i < 10) := credit B.G (B.sub hi) (B.saving i hi)
  have edge (i j : Nat) (h : i < j) (h' : j < 10) : adj x i j = link g (u i) (u j) := by
    simpa [ends,Nat.ne_of_lt h] using C.a _ _ (Nat.lt_trans h h') h'
  refine ⟨C.cap,?_,?_,?_,?_,?_,?_,?_,?_,?_,boardCuts B C⟩
  · intro i hi; rw [C.d i hi]; exact (cheap i hi).1
  · intro i j h hj
    rw [C.d i (by omega),C.d j hj]; exact B.order _ _ h hj
  · exact (sum_eq (l:=ten) (fun i hi => C.d i (mem hi))).trans B.total
  · have h := sum_le (l:=ten) (f:=fun i => Check.cost (x i))
        (g:=fun i => sum (u i) (smallWeight g)) (by
          intro i hi; rw [C.d i (mem hi)]; exact (cheap i (mem hi)).2)
    rw [← collect_sum,sum_perm B.whole] at h
    exact Nat.le_trans h B.G.cheap
  · intro i hi; rw [C.d i hi,← B.row]
    exact sum_eq fun j hj => C.a _ _ hi (mem hj)
  · intro i j lt hj eq prev
    rw [edge i j (by omega) hj,edge i (j-1) (by omega) (by omega)]
    rw [C.d _ (by omega),C.d j hj] at eq
    apply B.ties i (j-1) j (by omega) (by omega) hj eq
    intro k hk; rw [← edge k (j-1) (by omega) (by omega),← edge k j (by omega) hj,prev k hk]
  · intro i j hi hj
    rw [C.a _ _ hi hj,C.c _ _ (by omega) hj,C.c _ _ (by omega) hj]
    exact B.pair hi _
  · intro i hi big h
    rw [C.z _ (by omega)] at h
    rw [C.d _ (by omega)] at big
    have eq : Check.total ten (port x i) = degree g (p i) := by
      rw [← B.row]; exact sum_eq (fun j hj => C.c i j hi (mem hj))
    rw [eq,(B.part hi).2.2.2.2 big h]; exact Nat.le_refl _
  · intro i j hi hj; rw [C.z _ hi,C.z _ hj]; exact B.unique i j hi hj

end Bound.Short
#print axioms Bound.Short.model
