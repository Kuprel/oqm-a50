import Bound.Seven

/-! A cut which hides two more wires than its cost forces eight wires
to remain in every smaller overloaded cut supported on at most ten. -/
namespace Bound.Short
open Golay

def On (w s : Bits) := ∀ i, s i = false → w i = false
def Word (w s : Bits) := w ≠ emptyW ∧ On w s ∧ ∃ b, ConstCheck w b

theorem unique {x y s : Bits} (hx : Word x s) (hy : Word y s) (small : bw s ≤ 10) :
    x = y := by
  obtain ⟨nx,ox,b,cx⟩ := hx
  obtain ⟨ny,oy,t,cy⟩ := hy
  have ax := (minimal_word _ _ cx).resolve_left nx
  have ay := (minimal_word _ _ cy).resolve_left ny
  have checks : ConstCheck (bx x y) (b ^^ t) := by
    intro i
    rw [parity_add,cx,cy]
  rcases minimal_word _ _ checks with eq | big
  · funext i
    have h := congrFun eq i
    cases u : x i <;> cases v : y i <;> simp [bx,emptyW,u,v] at h ⊢
  have le : bw (bx x y) + (bw x + bw y) ≤ bw s + bw s := by
    unfold bw
    rw [← total_add, ← total_add, ← total_add]
    apply total_le
    intro i
    cases h : s i with
    | false => simp [bx,ox i h,oy i h]
    | true => unfold bx; cases x i <;> cases y i <;> decide
  omega

variable {ψ : Wave} {F : Family} {s : Bits} {z : Nat}

private theorem collision {p : Pa} (tp : TargetPa p) (pos : 0 < wt p)
    (supp : ∀ i, s i = false → p i = off) (b : Bool) (hz : ConstCheck (Zs p) b) :
    ∃ w, Word w s ∧ (b = false → dual w) := by
  by_cases h : Xs p = emptyW
  · have ne : Zs p ≠ emptyW := by
      intro eq
      have zero : wt p = 0 := by
        apply total_zero
        intro i
        change (Xs p i || Zs p i).toNat = 0
        rw [h,eq]; rfl
      omega
    exact ⟨Zs p,⟨ne,fun i hi => by simp [Zs,supp i hi,off],b,hz⟩,fun e => by subst b; exact hz⟩
  exact ⟨Xs p,⟨h,fun i hi => by simp [Xs,supp i hi,off],false,tp.1⟩,fun _ => tp.1⟩

theorem forced (h : Strong ψ F) (r : exactRay ψ) (e : Enc F s z) (gap : z < bw s) :
    ∃ w, Word w s := by
  obtain ⟨k,hk,c⟩ := e
  apply Classical.byContradiction
  intro bad
  have sz : 23 ≤ k := by
    apply Code.size
    apply c.imp
    intro u v o
    apply Classical.byContradiction
    intro ne
    obtain ⟨ev,pos⟩ := h u v ne
    have tp := eigen_target ev r
    obtain ⟨w,hw,_⟩ := collision (s:=s) tp pos
      (fun i hi => by simp [joinP,mix,o i hi,off]) _ (orth_constant tp.2)
    exact bad ⟨w,hw⟩
  omega

/-- Reserve one more bit for a Z syndrome. A collision now gives a dual word. -/
theorem forced_dual (h : Strong ψ F) (r : exactRay ψ) (e : Enc F s z)
    (gap : z + 2 ≤ bw s) : ∃ w, Word w s ∧ 8 ≤ bw w := by
  obtain ⟨k,hk,c⟩ := e
  apply Classical.byContradiction
  intro bad
  have sz : 23 ≤ k+1 := by
    apply Code.size
    apply (c.bit (fun u => parity (Zs (F u)) 0)).imp
    rintro u v ⟨o,eq⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨ev,pos⟩ := h u v ne
    have tp := eigen_target ev r
    have p := orth_constant tp.2
    have zero : parity (Zs (joinP (F u) (F v))) 0 = false := by
      change parity (bx (Zs (F u)) (Zs (F v))) 0 = false
      rw [parity_add,eq]; simp
    rw [zero] at p
    obtain ⟨w,hw,d⟩ := collision (s:=s) tp pos
      (fun i hi => by simp [joinP,mix,o i hi,off]) false p
    exact bad ⟨w,hw,(minimal_zero w (d rfl)).resolve_left hw.1⟩
  omega

/-- The maximum deficiency on ten or fewer positions is two. One
coordinate of a forced word tells the two Pauli components apart. -/
theorem capacity (h : Strong ψ F) (r : exactRay ψ) (e : Enc F s z)
    (small : bw s ≤ 10) : bw s ≤ z + 2 := by
  by_cases gap : z < bw s
  · obtain ⟨w,hw⟩ := forced h r e gap
    have someBit : ∃ i, w i = true := by
      apply Classical.byContradiction
      intro no
      apply hw.1
      funext i
      cases eq : w i with
      | false => rfl
      | true => exact False.elim (no ⟨i,eq⟩)
    obtain ⟨i,hi⟩ := someBit
    obtain ⟨k,hk,c⟩ := e
    have sz : 23 ≤ k+1+1 := by
      apply Code.size
      apply ((c.bit (fun u => (F u i).1)).bit (fun u => (F u i).2)).imp
      rintro u v ⟨⟨out,eqx⟩,eqz⟩
      apply Classical.byContradiction
      intro ne
      obtain ⟨ev,pos⟩ := h u v ne
      have tp := eigen_target ev r
      let t : Bits := fun j => if i = j then false else s j
      obtain ⟨a,ha,_⟩ := collision (s:=t) tp pos (by
        intro j hj
        by_cases ij : i = j
        · subst j; simp [joinP,mix,off,eqx,eqz]
        · simp [t,ij] at hj
          simp [joinP,mix,off,out j hj]) _ (orth_constant tp.2)
      have ax : Word a s :=
        ⟨ha.1,fun j hj => ha.2.1 _ (by simp [t,hj]),ha.2.2⟩
      have zero : a i = false := ha.2.1 _ (by simp [t])
      rw [unique ax hw small,hi] at zero
      exact Bool.noConfusion zero
    omega
  · omega

/-- Each wire outside core can individually be omitted at a still deficient cut.
No assumption is made that the omissions can occur simultaneously. -/
theorem keep_eight (h : Strong ψ F) (r : exactRay ψ) (e : Enc F s z)
    (gap : z + 2 ≤ bw s) (small : bw s ≤ 10) (core : Bits)
    (drop : ∀ i, s i = true → core i = false →
      ∃ t c, On t s ∧ t i = false ∧ Enc F t c ∧ c < bw t) : 8 ≤ bw core := by
  obtain ⟨w,hw,big⟩ := forced_dual h r e gap
  refine Nat.le_trans big (total_le ?_)
  intro i
  cases a : core i with
  | true => cases w i <;> decide
  | false =>
    cases b : s i with
    | false => simp [hw.2.1 i b]
    | true =>
      obtain ⟨t,c,sub,miss,enc,cost⟩ := drop i b a
      obtain ⟨v,hv⟩ := forced h r enc cost
      have vs : Word v s := ⟨hv.1,fun j hj => hv.2.1 j (sub j hj),hv.2.2⟩
      rw [unique hw vs small,hv.2.1 i miss]; decide

end Bound.Short
#print axioms Bound.Short.forced
#print axioms Bound.Short.forced_dual
#print axioms Bound.Short.capacity
#print axioms Bound.Short.keep_eight
