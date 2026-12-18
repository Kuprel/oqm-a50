import Finite.Local

namespace Compact
open Golay

def op (i : Wire) (b : Bool) : Local := if b then .h i else .s i

def slice (q : Wire) (w : Bits) (ψ : Wave) : Column :=
  (ψ (put w q false), ψ (put w q true))

theorem put_put (w : Bits) (q : Wire) (a b : Bool) :
    put (put w q a) q b = put w q b := by
  funext i; by_cases e : i=q <;> simp [put,e]

theorem slice_step (q : Wire) (w : Bits) (ψ : Wave) (b : Bool) :
    slice q w (applyLocal ψ (op q b)) = step (slice q w ψ) b := by
  have eq (a : Bool) : put w q a q = a := by simp [put]
  cases b <;> simp [slice,op,applyLocal,eq,put_put,step]

theorem slice_run (q : Wire) (w : Bits) (ψ : Wave) (l : List Bool) :
    slice q w ((l.map (op q)).foldl applyLocal ψ) = run l (slice q w ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons b l ih => rw [List.map_cons,List.foldl_cons,ih,slice_step];rfl

theorem slice_eq (q : Wire) (w : Bits) (ψ : Wave) :
    (if w q then (slice q w ψ).2 else (slice q w ψ).1) = ψ w := by
  have h : put w q (w q) = w := by funext i; by_cases e : i = q <;> simp [put,e]
  cases a : w q <;> rw [a] at h <;> simp [slice,h]

theorem norm_one (q : Wire) (i : Index) (b : Bool) (ψ : Wave) :
    Scales (((b::word i).map (op q)).foldl applyLocal ψ)
      (((word (prepend i b).1).map (op q)).foldl applyLocal ψ) := by
  obtain ⟨a,c⟩ := scale_ok (prepend i b).2
  refine ⟨_,a,c,?_⟩
  intro w
  rw [← slice_eq q w (((b::word i).map (op q)).foldl applyLocal ψ),← slice_eq q w (((word (prepend i b).1).map (op q)).foldl applyLocal ψ)]
  rw [slice_run,slice_run,transition]
  cases w q <;> rfl

theorem put_swap {i j : Wire} (ne : i ≠ j) (w : Bits) (a b : Bool) :
    put (put w i a) j b = put (put w j b) i a := by
  funext q; by_cases e : q=i
  · simp [e,put,ne]
  · simp [put,e]

theorem separate {i j : Wire} (ne : i ≠ j) (a b : Bool) (ψ : Wave) :
    applyLocal (applyLocal ψ (op i a)) (op j b) =
      applyLocal (applyLocal ψ (op j b)) (op i a) := by
  have pj (w : Bits) (s : Bool) : put w i s j = w j := by simp [put,Ne.symm ne]
  have pi' (w : Bits) (s : Bool) : put w j s i = w i := by simp [put,ne]
  funext w
  cases a <;> cases b <;> cases h : w i <;> cases k : w j <;>
    simp [op,applyLocal,pj,pi',put_swap ne,h,k,plus,minus,mulI,Prod.ext_iff] <;>
    (try constructor) <;> omega

theorem pass {i j : Wire} (ne : i ≠ j) (a : Bool) (l : List Bool) (ψ : Wave) :
    (l.map (op j)).foldl applyLocal (applyLocal ψ (op i a)) =
      applyLocal ((l.map (op j)).foldl applyLocal ψ) (op i a) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons b l ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,separate ne,ih]

abbrev Block := Wire → Index

def unpack (l : List Wire) (B : Block) : List Local :=
  l.flatMap fun q => (word (B q)).map (op q)

def change (B : Block) (i : Wire) (a : Bool) : Block :=
  fun j => if j = i then (prepend (B i) a).1 else B j

theorem insert {l : List Wire} {i : Wire} (hi : i ∈ l) (nd : l.Nodup)
    (B : Block) (a : Bool) (ψ : Wave) :
    Scales ((unpack l B).foldl applyLocal (applyLocal ψ (op i a)))
      ((unpack l (change B i a)).foldl applyLocal ψ) := by
  induction l generalizing ψ with
  | nil => contradiction
  | cons j t ih =>
    obtain ⟨hj,nt⟩ := List.nodup_cons.mp nd
    have unfold_list (D : Block) :
        unpack (j::t) D = (word (D j)).map (op j) ++ unpack t D := rfl
    rw [unfold_list,unfold_list,List.foldl_append,List.foldl_append]
    by_cases e : i = j
    · subst j
      have rest : unpack t (change B i a) = unpack t B := by
        unfold unpack
        rw [List.flatMap_def,List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro x hx
        have ne : x ≠ i := by intro h; subst x; contradiction
        simp [change,ne]
      rw [rest,show change B i a i = (prepend (B i) a).1 by simp [change]]
      exact (norm_one i (B i) a ψ).more _
    · rw [pass e,show change B i a j = B j by simp [change,Ne.symm e]]
      exact ih ((List.mem_cons.mp hi).resolve_left e) nt _

def expand (B : Block) := unpack wires B

theorem normalize (l : List Local) :
    ∃ B : Block, ∀ ψ : Wave, Scales (l.foldl applyLocal ψ) ((expand B).foldl applyLocal ψ) := by
  induction l with
  | nil =>
    have z : expand (fun _ => 0) = [] := by rfl
    exact ⟨fun _ => 0,fun ψ => by rw [z]; exact same ψ⟩
  | cons o l ih =>
    obtain ⟨B,h⟩ := ih
    have aux (q : Wire) (a : Bool) :
        ∀ ψ, Scales ((op q a::l).foldl applyLocal ψ) ((expand (change B q a)).foldl applyLocal ψ) :=
      fun ψ => (h _).trans (insert (List.mem_finRange q) (List.nodup_finRange _) B a ψ)
    cases o with
    | h i => exact ⟨_,aux i true⟩
    | s i => exact ⟨_,aux i false⟩

end Compact
