import Proof.Lemmas.Flow

namespace Golay

theorem spare_wire (l : Layer) (v : l.valid) : ∃ b, b ∉ ends l.gates := by
  have len (g : List Pair) : (ends g).length = 2 * g.length := by
    induction g with
    | nil => rfl
    | cons e g ih =>
      change (e.1 :: e.2 :: ends g).length = 2 * (g.length + 1)
      rw [List.length_cons,List.length_cons,ih]; omega
  apply Classical.byContradiction
  intro h
  have sub : wires ⊆ ends l.gates := by
    intro i _
    exact Classical.byContradiction (fun hi => h ⟨i,hi⟩)
  have a := (List.nodup_finRange 23).length_le_of_subset sub
  have b := (show (ends l.gates).Nodup from v).length_le_of_subset
    (show ends l.gates ⊆ wires from fun {_} _ => List.mem_finRange _)
  unfold wires at b
  rw [List.length_finRange,len] at a
  rw [List.length_finRange,len] at b
  omega

def ClosedOn (g : List Pair) (A : Wire → Prop) :=
  ∀ e ∈ g, A e.1 ↔ A e.2

theorem mem_ends {g : List Pair} {e : Pair} (h : e ∈ g) :
    e.1 ∈ ends g ∧ e.2 ∈ ends g :=
  ⟨List.mem_flatMap.mpr ⟨e,h,by simp⟩,List.mem_flatMap.mpr ⟨e,h,by simp⟩⟩

theorem closed_idle {g : List Pair} {b : Wire} (h : b ∉ ends g) :
    ClosedOn g (fun i => i = b) := by
  intro e he
  have ht := mem_ends he
  exact iff_of_false (fun f => h (f ▸ ht.1)) (fun f => h (f ▸ ht.2))

theorem closed_pair {g : List Pair} {b : Wire} (hg : Good g) (h : b ∈ ends g) :
    ∃ a, a ≠ b ∧ a ∈ ends g ∧ ClosedOn g (fun i => i = a ∨ i = b) := by
  induction g with
  | nil => simp [ends] at h
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨ne,hx,hy,gg⟩ := good_cons hg
    have pair : ClosedOn ((x,y)::g) (fun i => i = x ∨ i = y) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · obtain ⟨hu₁,hu₂⟩ := mem_ends hu
        exact iff_of_false (by rintro (e|e); exact hx (e ▸ hu₁); exact hy (e ▸ hu₁))
          (by rintro (e|e); exact hx (e ▸ hu₂); exact hy (e ▸ hu₂))
    change b ∈ x::y::ends g at h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨y,Ne.symm ne,by simp [ends],fun u hu => by simpa only [or_comm] using (pair u hu)⟩
    · exact ⟨x,ne,by simp [ends],pair⟩
    · obtain ⟨a,ab,ha,cl⟩ := ih gg h
      refine ⟨a,ab,(by change a ∈ x::y::ends g; simp [ha]),?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · change (x = a ∨ x = b) ↔ (y = a ∨ y = b)
        exact iff_of_false (by rintro (e|e); exact hx (e.symm ▸ ha); exact hx (e.symm ▸ h))
          (by rintro (e|e); exact hy (e.symm ▸ ha); exact hy (e.symm ▸ h))
      · exact cl u hu

def Inside (A : Wire → Prop) (p : Pa) := ∀ i, ¬A i → p i = off

theorem locals_in {A : Wire → Prop} {p : Pa} (hp : Inside A p) (l : List Local) :
    Inside A (localsP p l) := by
  induction l generalizing p with
  | nil => exact hp
  | cons o l ih =>
    apply ih (p := oneP p o)
    intro i hi
    cases o <;> simp [oneP,hp i hi,hAxis,sAxis,off]

theorem gates_in {A : Wire → Prop} {p : Pa} {g : List Pair}
    (hp : Inside A p) (hc : ClosedOn g A) : Inside A (gatesP p g) := by
  induction g generalizing p with
  | nil => exact hp
  | cons e g ih =>
    have he := hc e List.mem_cons_self
    apply ih (p:=cxP p e) _ (fun x h => hc _ (List.mem_cons_of_mem _ h))
    intro i hi
    unfold cxP
    split
    · next ea =>
      subst i
      rw [hp _ hi,hp _ (mt he.mpr hi)]; rfl
    · split
      · next eb =>
        subst i
        rw [hp _ hi,hp _ (mt he.mp hi)]; rfl
      · exact hp i hi

def firstRow (start : List Local) (l : Layer) (i : Wire) :=
  roundP (localsP (zAt i) start) l

theorem first_in {A : Wire → Prop} {l : Layer} {i : Wire} (s : List Local)
    (hi : A i) (hc : ClosedOn l.gates A) : Inside A (firstRow s l i) := by
  have hp : Inside A (zAt i) := by
    intro j hj
    have ne : j ≠ i := by intro e; subst j; contradiction
    simp [zAt,ne,off]
  exact locals_in (gates_in (locals_in hp s) hc) _

theorem in_join {A : Wire → Prop} {p q : Pa} (hp : Inside A p) (hq : Inside A q) :
    Inside A (joinP p q) := by
  intro i hi
  rw [joinP,hp i hi,hq i hi]; rfl

theorem active_away {l : Layer} (hl : l.valid) {a b : Wire} (ne : a ≠ b)
    (hb : b ∉ ends l.gates) (p : Pa) (hp : Inside (fun i => i = a ∨ i = b) p)
    (hw : 2 ≤ wt (roundP p l)) : active (p a) = 1 := by
  have hu := (idle_flow l hl b hb p p).1
  have wp : wt p = active (p a) + active (p b) :=
    total_pair a b ne _ (by intro i h k; rw [hp i (not_or_intro h k)]; rfl)
  have cap : ∀ u : Axis, active u ≤ 1 := by decide
  have ha := cap (p a)
  have ht := cap (p b)
  omega

theorem bell_start {l : Layer} (hl : l.valid) {a b : Wire} (ne : a ≠ b)
    (hb : b ∉ ends l.gates) (p q : Pa) (hp : Inside (fun i => i = a ∨ i = b) p)
    (hq : Inside (fun i => i = a ∨ i = b) q)
    (even : clash p q % 2 = 0)
    (hw : 2 ≤ wt (roundP p l)) (hv : 2 ≤ wt (roundP q l))
    (hr : 2 ≤ wt (roundP (joinP p q) l)) :
    mass p q = 2 ∧ clash p q = 2 ∧ occupied (p b) (q b) = 1 := by
  have sa := active_away hl ne hb p hp hw
  have sb := active_away hl ne hb q hq hv
  have sc := active_away hl ne hb _ (in_join hp hq) hr
  have tb : ∀ x y : Axis, active x = 1 → active y = 1 → active (mix x y) = 1 →
      cross x y = 1 := by decide
  have cap : ∀ x y : Axis, cross x y ≤ 1 ∧ (cross x y = 1 → occupied x y = 1) := by decide
  have d := tb _ _ sa sb sc
  have e : clash p q = cross (p a) (q a) + cross (p b) (q b) :=
    total_pair a b ne _ (by
      intro i h k; rw [hp i (not_or_intro h k),hq i (not_or_intro h k)]; rfl)
  have t : mass p q = occupied (p a) (q a) + occupied (p b) (q b) :=
    total_pair a b ne _ (by
      intro i h k; rw [hp i (not_or_intro h k),hq i (not_or_intro h k)]; rfl)
  have e₁ := (cap (p b) (q b)).1
  have d' : cross (p b) (q b) = 1 := by omega
  have f := (cap _ _).2 d
  have g := (cap _ _).2 d'
  omega
end Golay
