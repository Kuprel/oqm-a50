import Bound.Distance
import Bound.Contract

/-!
The vertices q i are the current wire ends. Insert an edge for a CNOT.
At an end that has now reached degree two, attach a new output edge. Its
previous representative becomes trivalent. A wire's first CNOT contributes
no such additional edge at that end.
-/

namespace Bound
open Golay

structure View (g : Net) (q : Wire → V) (F : Family) (n : Nat) : Prop where
  unique : ∀ i j, q i = q j → i = j
  plain : ∀ e ∈ g, e.w = 0
  internal : ∀ z, (∀ i, z ≠ q i) → deg g z = 0 ∨ deg g z = 3
  book : g.length + total (fun i => deg g (q i)) = 3*n
  cutBound : ∀ f : Paint, Enc F (fun i => f (q i)) (cut g f)

def Realized (F : Family) (n : Nat) : Prop :=
  ∃ g q, View g q F n ∧ ∀ i, deg g (q i) ≤ 1

theorem first : Realized start 0 := by
  refine ⟨[],Fin.val,⟨fun i j h => Fin.ext h,by simp,fun z _ => .inl rfl,?_,?_⟩,
      fun _ => Nat.zero_le _⟩
  · have e := total_zero (fun (i : Wire) => deg [] i.val) (fun i => rfl)
    rw [e]; rfl
  · exact fun f => initial_enc _

theorem fresh (g : Net) (q : Wire → V) :
    ∃ z : V, (∀ i, z ≠ q i) ∧ deg g z = 0 := by
  obtain ⟨l,_,h⟩ := vertices g
  let u := l ++ wires.map q
  let z := u.sum + 1
  have nz : z ∉ u := by
    intro e
    have a := sum_perm (List.perm_cons_erase e) id
    rw [sum_cons] at a
    have b : sum u id = u.sum := by simp [sum]
    rw [b] at a
    change u.sum = u.sum + 1 + _ at a
    exact Nat.not_succ_le_self u.sum (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq a.symm))
  refine ⟨z,?_,?_⟩
  · intro i hi
    exact nz (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,hi.symm⟩)))
  · have zero : ∀ t : Net, (∀ i ∈ t, i.u ∈ l ∧ i.v ∈ l) → deg t z = 0 := by
      intro t
      induction t with
      | nil => intro; rfl
      | cons i t ih =>
        intro ht
        have p := ht _ List.mem_cons_self
        have zu : z ≠ i.u := fun a => nz (List.mem_append.mpr (.inl (a.symm ▸ p.1)))
        have zv : z ≠ i.v := fun a => nz (List.mem_append.mpr (.inl (a.symm ▸ p.2)))
        rw [deg_cons,hit_ne zu,hit_ne zv,ih (fun j he => ht _ (List.mem_cons_of_mem _ he))]
    exact zero g h

theorem adjust (p r : Wire → Nat) (i : Wire)
    (h : ∀ j, j ≠ i → p j = r j) : total p + r i = total r + p i := by
  rw [total_erase i,total_erase i r]
  have e : over (wires.erase i) p = over (wires.erase i) r := by
    apply over_congr; intro j hj
    exact h j (by intro eq; subst j; exact (List.nodup_finRange _).not_mem_erase hj)
  rw [e];omega

theorem advance {g : Net} {q : Wire → V} {F : Family} {n : Nat} (v : View g q F n)
    (i : Wire) (bound : deg g (q i) ≤ 2) :
    ∃ t r, View t r F n ∧ deg t (r i) ≤ 1 ∧ ∀ j, j ≠ i → deg t (r j) = deg g (q j) := by
  by_cases low : deg g (q i) ≤ 1
  · exact ⟨g,q,v,low,fun _ _ => rfl⟩
  obtain ⟨z,new,nz⟩ := fresh g q
  let t := (⟨q i,z,0⟩ : Edge)::g
  let r := fun j : Wire => if j = i then z else q j
  have ri : r i = z := by simp [r]
  have elsewhere (j : Wire) (h : j ≠ i) : r j = q j := if_neg h
  have di : deg t (r i) = 1 := by simp [t,ri,hit_ne (new i),nz]
  have dj (j : Wire) (h : j ≠ i) : deg t (r j) = deg g (q j) := by
    have k : q j ≠ q i := fun e => h (v.unique _ _ e)
    rw [elsewhere j h]
    simp [t,hit_ne k,hit_ne (new j).symm]
  refine ⟨t,r,⟨?_,?_,?_,?_,?_⟩,Nat.le_of_eq di,dj⟩
  · intro j k
    by_cases a : j = i <;> by_cases b : k = i
    · exact fun _ => a.trans b.symm
    · rw [a,ri,elsewhere k b]; exact fun h => False.elim (new k h)
    · rw [b,ri,elsewhere j a]; exact fun h => False.elim (new j h.symm)
    · rw [elsewhere j a,elsewhere k b]; exact v.unique _ _
  · intro e h
    rcases List.mem_cons.mp h with h|h
    · subst e; rfl
    · exact v.plain e h
  · intro a outside
    have ne : a ≠ z := by rw [← ri]; exact outside _
    by_cases e : a = q i
    · subst a; rw [deg_cons,hit_self,hit_ne ne]; omega
    have k : ∀ j, a ≠ q j := by
      intro j; by_cases h : j = i
      · rw [h]; exact e
      · rw [← elsewhere j h]; exact outside j
    simpa [t,hit_ne ne,hit_ne e] using v.internal a k
  · have a := adjust (fun j => deg t (r j)) (fun j => deg g (q j)) i dj
    have b := v.book
    rw [di] at a
    have h : t.length = g.length+1 := rfl
    omega
  · intro f
    rw [cut_cons,← ri]
    exact (v.cutBound f).shift (t:=fun j => f (r j)) i
      (fun j h => congrArg f (elsewhere j h).symm)

theorem Realized.gate {F : Family} {n : Nat} (H : Realized F n) {a b : Wire} (ab : a ≠ b) :
    Realized (fun u => cxP (F u) (a,b)) (n+1) := by
  obtain ⟨g,q,v,ends⟩ := H
  let r := (⟨q a,q b,0⟩ : Edge)::g
  have sumHit (i : Wire) : total (fun j => hit (q j) (q i)) = 1 := by
    rw [total_single i (fun j => hit (q j) (q i)) (fun j ne => hit_ne (fun e => ne (v.unique _ _ e))),hit_self]
  have h : View r q (fun u => cxP (F u) (a,b)) (n+1) := by
    refine ⟨v.unique,?_,?_,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with p|p
      · subst e; rfl
      · exact v.plain _ p
    · intro z hz
      simpa [r,hit_ne (hz a),hit_ne (hz b)] using v.internal z hz
    · have h := v.book
      have f : (fun i => deg r (q i)) =
          fun i => hit (q i) (q a) + hit (q i) (q b) + deg g (q i) := by
        funext i; exact deg_cons _ _ _
      rw [f,total_add,total_add,sumHit,sumHit]
      have len : r.length = g.length+1 := rfl
      omega
    · intro f; exact (v.cutBound f).gate a b
  have ne : q a ≠ q b := fun e => ab (v.unique a b e)
  have da : deg r (q a) ≤ 2 := by have := ends a; simp [r,hit_ne ne]; omega
  have db : deg r (q b) ≤ 2 := by have := ends b; simp [r,hit_ne ne.symm]; omega
  obtain ⟨s,l,k,ka,ks⟩ := advance h a da
  obtain ⟨t,p,j,jb,jt⟩ := advance k b (by rw [ks b ab.symm];exact db)
  refine ⟨t,p,j,?_⟩
  intro i
  by_cases ib : i = b
  · subst i; exact jb
  rw [jt i ib]
  by_cases ia : i = a
  · subst i; exact ka
  rw [ks i ia]
  have xa : q i ≠ q a := fun eq => ia (v.unique _ _ eq)
  have xb : q i ≠ q b := fun eq => ib (v.unique _ _ eq)
  simpa [r,hit_ne xa,hit_ne xb] using ends i

theorem Realized.locals {F : Family} {n : Nat} (H : Realized F n) (l : List Local) :
    Realized (fun u => localsP (F u) l) n := by
  obtain ⟨g,q,v,k⟩ := H
  exact ⟨g,q,⟨v.unique,v.plain,v.internal,v.book,fun f => (v.cutBound f).localOps l⟩,k⟩

theorem Realized.gates {F : Family} {n : Nat} (H : Realized F n) {l : List Pair} (v : Good l) :
    Realized (fun u => gatesP (F u) l) (n+l.length) := by
  induction l generalizing F n with
  | nil => exact H
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨ne,_,_,hl⟩ := good_cons v
    rw [List.length_cons,show n + (l.length+1) = n+1+l.length by omega]
    exact ih (H.gate ne) hl

theorem represent (s : List Local) (l : List Layer) (v : ∀ a ∈ l, Layer.valid a) :
    ∃ F, Strong (l.foldl applyLayer (s.foldl applyLocal initial)) F ∧
      Realized F (l.map (fun a => a.gates.length)).sum := by
  suffices aux : ∀ (t : List Layer) (ψ : Wave) (F : Family) (n : Nat),
      (∀ a ∈ t, Layer.valid a) → Strong ψ F → Realized F n →
      ∃ K, Strong (t.foldl applyLayer ψ) K ∧
        Realized K (n + (t.map (fun a => a.gates.length)).sum) by
    simpa only [Nat.zero_add] using aux l _ _ _ v (at_input.before s) (first.locals s)
  intro t
  induction t with
  | nil =>
    intro ψ F n _ st h
    exact ⟨F,st,h⟩
  | cons a t ih =>
    intro ψ F n val st h
    have k := val _ List.mem_cons_self
    have q := (h.gates (show Good a.gates from k)).locals a.afterGates
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact ih _ _ _ (fun i hi => val i (List.mem_cons_of_mem _ hi)) (st.layer k) q

end Bound
