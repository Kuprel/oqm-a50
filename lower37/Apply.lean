import lower37.Layers
import lower37.Prices
namespace Bound.Short
variable {g : Net} {l : List V} {x : V} {p q r : Port}

noncomputable def arm (G : Graph g l) (x : V) (p : Port) : Arm :=
  ⟨p.2,val G x p 1,val G x p 2,val G x p 3,val G x p 4,val G x p 5⟩

theorem valid (G : Graph g l) (h : p ∈ ports g x) : Valid (arm G x p) :=
  ⟨val_mono G _ _ (by decide) (by decide),val_mono G _ _ (by decide) (by decide),
   val_mono G _ _ (by decide) (by decide),val_mono G _ _ (by decide) (by decide),
   val_bound G h (n:=3) (by decide),val_bound G h (n:=5) (by decide)⟩

theorem dist (a b c : Nat) : a + max b c = max (a+b) (a+c) := by omega

theorem mem3 (h : (ports g x).Perm [p,q,r]) : p ∈ ports g x := h.mem_iff.mpr (by simp)
theorem back {p : Port} (h : p ∈ ports g x) : (x,p.2) ∈ ports g p.1 := by
  obtain ⟨e,he,z⟩ := List.mem_flatMap.mp h
  apply List.mem_flatMap.mpr
  refine ⟨e,he,?_⟩
  rcases List.mem_append.mp z with a|a <;> split at a <;> simp at a <;> subst p <;> simp_all

/-- Supply one allocation of the size budget for each term under a maximum. -/
local macro "allocation " t:term : tactic =>
  `(tactic| (have h := $t; simp +decide [few] at h; omega))
theorem outward (G : Graph g l) (hx : x ∈ l) (h : (ports g x).Perm [p,q,r]) :
    price (send p.2 (arm G x q) (arm G x r)) ≤ price (arm G p.1 (x,p.2)) := by
  have zq := val_zero G (mem3 (rotate h))
  have zr := val_zero G (mem3 (rotate (rotate h)))
  apply monotone (x:=send p.2 (arm G x q) (arm G x r)) (valid G (back (mem3 h))) rfl
  all_goals simp only [arm,send,two,four,Nat.sub_le_iff_le_add,dist,Nat.max_le]
  all_goals repeat' apply And.intro
  · allocation send_bound G hx h 0 0 (by decide)
  · allocation send_bound G hx h 1 0 (by decide)
  · allocation send_bound G hx h 0 1 (by decide)
  · allocation send_bound G hx h 2 0 (by decide)
  · allocation send_bound G hx h 0 2 (by decide)
  · allocation send_bound G hx h 1 1 (by decide)
  · allocation send_bound G hx h 3 0 (by decide)
  · allocation send_bound G hx h 0 3 (by decide)
  · allocation send_bound G hx h 1 2 (by decide)
  · allocation send_bound G hx h 2 1 (by decide)
  · allocation send_bound G hx h 4 0 (by decide)
  · allocation send_bound G hx h 0 4 (by decide)
  · allocation send_bound G hx h 2 2 (by decide)
  · allocation send_bound G hx h 1 3 (by decide)
  · allocation send_bound G hx h 3 1 (by decide)

theorem incoming_charge (G : Graph g l) (hx : x ∈ l) (h : (ports g x).Perm [p,q,r]) :
    left (arm G x p) (arm G x q) (arm G x r) ≤ right (arm G x p) (arm G x q) (arm G x r) := by
  have zp := val_zero G (mem3 h)
  have zq := val_zero G (mem3 (rotate h))
  have zr := val_zero G (mem3 (rotate (rotate h)))
  have w := weights h
  apply charge (valid G (mem3 h)) (valid G (mem3 (rotate h))) (valid G (mem3 (rotate (rotate h))))
  · simp only [arm,load,starTwo,two,dist,Nat.max_le]
    repeat' apply And.intro
    · allocation star G hx h 2 0 0 (by decide)
    · allocation star G hx h 0 2 0 (by decide)
    · allocation star G hx h 1 1 0 (by decide)
    · allocation star G hx h 0 2 0 (by decide)
    · allocation star G hx h 0 0 2 (by decide)
    · allocation star G hx h 0 1 1 (by decide)
    · allocation star G hx h 0 0 2 (by decide)
    · allocation star G hx h 2 0 0 (by decide)
    · allocation star G hx h 1 0 1 (by decide)
  · simp only [arm,load,starFive,five,dist,Nat.max_le]
    repeat' apply And.intro
    · allocation star G hx h 5 0 0 (by decide)
    · allocation star G hx h 0 5 0 (by decide)
    · allocation star G hx h 1 4 0 (by decide)
    · allocation star G hx h 4 1 0 (by decide)
    · allocation star G hx h 2 3 0 (by decide)
    · allocation star G hx h 3 2 0 (by decide)
    · allocation star G hx h 0 5 0 (by decide)
    · allocation star G hx h 0 0 5 (by decide)
    · allocation star G hx h 0 1 4 (by decide)
    · allocation star G hx h 0 4 1 (by decide)
    · allocation star G hx h 0 2 3 (by decide)
    · allocation star G hx h 0 3 2 (by decide)
    · allocation star G hx h 0 0 5 (by decide)
    · allocation star G hx h 5 0 0 (by decide)
    · allocation star G hx h 4 0 1 (by decide)
    · allocation star G hx h 1 0 4 (by decide)
    · allocation star G hx h 3 0 2 (by decide)
    · allocation star G hx h 2 0 3 (by decide)
    · allocation star G hx h 3 1 1 (by decide)
    · allocation star G hx h 1 3 1 (by decide)
    · allocation star G hx h 1 1 3 (by decide)
    · allocation star G hx h 2 2 1 (by decide)
    · allocation star G hx h 1 2 2 (by decide)
    · allocation star G hx h 2 1 2 (by decide)

end Bound.Short
#print axioms Bound.Short.incoming_charge
