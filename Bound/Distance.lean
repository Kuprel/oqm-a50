import Bound.Signal

namespace Bound
open Golay

def Strong (ψ : Wave) (F : Family) :=
  ∀ u v, u ≠ v → Eigen ψ (joinP (F u) (F v)) ∧ 0 < wt (joinP (F u) (F v))

theorem at_input : Strong initial start := by
  intro u v ne
  refine ⟨eigen_initial _ (by intro i; rfl),?_⟩
  apply Nat.pos_of_ne_zero
  intro hw
  apply ne
  funext i
  unfold wt at hw
  rw [total_erase i] at hw
  have a : active (joinP (start u) (start v) i) = 0 := Nat.eq_zero_of_add_eq_zero_right hw
  change (false || (u i ^^ v i)).toNat = 0 at a
  cases hu : u i <;> cases hv : v i <;> simp_all

theorem Strong.before {ψ : Wave} {F : Family} (s : Strong ψ F) (o : List Local) :
    Strong (o.foldl applyLocal ψ) (fun u => localsP (F u) o) := by
  intro u v ne
  rw [← localsP_join,locals_wt]
  exact ⟨eigen_locals (s u v ne).1 _,(s u v ne).2⟩

theorem Strong.layer {ψ : Wave} {F : Family} (s : Strong ψ F)
    {l : Layer} (val : l.valid) :
    Strong (applyLayer ψ l) (fun u => roundP (F u) l) := by
  intro u v ne
  rw [← roundP_join]
  obtain ⟨h,p⟩ := s u v ne
  have q := (step_wt l val (joinP (F u) (F v))).2
  exact ⟨eigen_round h val,by omega⟩

theorem terminal_cut {ψ : Wave} {F : Family} (h : Strong ψ F) (r : exactRay ψ)
    {s : Bits} {z : Nat} (e : Enc F s z) (small : bw s ≤ 6) : bw s ≤ z := by
  obtain ⟨k,hk,c⟩ := e
  suffices 23 ≤ k by omega
  apply Code.size (k:=k)
  apply c.imp
  intro u v eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b⟩ := h u v ne
  have q := target_distance _ (eigen_target a r) b
  have t : wt (joinP (F u) (F v)) ≤ bw s := by
    apply total_le
    intro i
    cases hsi : s i with
    | false => simp [active,joinP,mix,eq i hsi]
    | true => unfold active; cases ((joinP (F u) (F v) i).1 || (joinP (F u) (F v) i).2) <;> decide
  omega
end Bound
