import Finite.Blocks
import Proof.Lemmas.Block

namespace Compact
open Golay

structure Stage where
  edges : List Pair
  after : Block

def Stage.read (l : Stage) : Layer := ⟨l.edges,expand l.after⟩
def Stage.legal (l : Stage) : Prop :=
  l.read.valid ∧ 1 ≤ l.edges.length ∧ l.edges.length ≤ 11

def size (ls : List Layer) := (ls.map (fun l => l.gates.length)).sum

theorem width (l : Layer) (h : l.valid) : l.gates.length ≤ 11 := by
  have s := (show (ends l.gates).Nodup from h).length_le_of_subset
    (show ends l.gates ⊆ wires from fun {_} _ => List.mem_finRange _)
  have len (g : List Pair) : (ends g).length = 2 * g.length := by
    induction g with
    | nil => rfl
    | cons e g ih =>
      change (e.1 :: e.2 :: ends g).length = 2 * (g.length + 1)
      rw [List.length_cons,List.length_cons,ih]; omega
  unfold wires at s
  rw [List.length_finRange,len] at s
  omega

def Packed (s : List Local) (ls : List Layer) : Prop :=
  ∃ (B : Block) (r : List Stage),
    (∀ t ∈ r, t.legal) ∧ r.length ≤ ls.length ∧ r.length ≤ size ls ∧
    size (r.map Stage.read) = size ls ∧
    ∀ ψ φ, Scales ψ φ →
    Scales (ls.foldl applyLayer (s.foldl applyLocal ψ))
      ((r.map Stage.read).foldl applyLayer ((expand B).foldl applyLocal φ))

/-- Fold the local operations on empty layers into their predecessor. -/
theorem pack (ls : List Layer) (h : ∀ t ∈ ls, t.valid) (s : List Local) : Packed s ls := by
  induction ls generalizing s with
  | nil =>
    obtain ⟨B,p⟩ := normalize s
    exact ⟨B,[],by simp,Nat.le_refl _,Nat.le_refl _,rfl,
      fun ψ φ k => (k.more s).trans (p φ)⟩
  | cons t ls ih =>
    have val := h t List.mem_cons_self
    specialize ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    have sz : size (t::ls) = t.gates.length + size ls := by simp [size]
    by_cases z : t.gates = []
    · obtain ⟨B,r,hr,dr,mr,er,c⟩ := ih (s ++ t.afterGates)
      rw [z,List.length_nil,Nat.zero_add] at sz
      refine ⟨B,r,hr,by simp;omega,sz.symm ▸ mr,er.trans sz.symm,?_⟩
      intro ψ φ k
      simpa only [List.foldl_append,List.foldl_cons,applyLayer,z,List.foldl_nil] using c ψ φ k
    · obtain ⟨B,p⟩ := normalize s
      obtain ⟨C,r,hr,dr,mr,er,c⟩ := ih t.afterGates
      have pos : 1 ≤ t.gates.length := by cases eq : t.gates <;> simp_all
      let a : Stage := ⟨t.gates,C⟩
      refine ⟨B,a::r,?_,by simp only [List.length_cons];omega,
        by simp only [List.length_cons];omega,?_,?_⟩
      · intro t' ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ⟨val,pos,width t val⟩
        · exact hr t' ht
      · rw [sz]
        change t.gates.length + size (r.map Stage.read) = _
        rw [er]
      · intro ψ φ k
        have step := ((k.more s).trans (p φ)).gates t.gates
        exact c _ _ step

end Compact
