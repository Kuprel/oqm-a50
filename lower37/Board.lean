import lower37.Order
namespace Bound.Short
open Check
abbrev Slots := Nat → Block
def collect (u : Slots) (s : List Nat) := (s.map u).flatten
theorem inTen {i : Nat} (h : i < 10) : i ∈ ten := by simp [ten]; omega
theorem collect_perm {s t : List Nat} (p : s.Perm t) (u : Slots) :
    (collect u s).Perm (collect u t) := (p.map u).flatten
theorem collect_app (u : Slots) (s t : List Nat) :
    collect u (s++t) = collect u s ++ collect u t := by simp [collect]
theorem collect_sum (u : Slots) (s : List Nat) (f : V → Nat) :
    sum (collect u s) f = sum s (fun i => sum (u i) f) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [show collect u (a::s) = u a ++ collect u s by simp [collect],app,ih,sum_cons]

theorem nodup_collect {u : Slots} {s : List Nat} (h : (collect u ten).Nodup)
    (hs : s.Nodup) (sub : ∀ i ∈ s, i < 10) : (collect u s).Nodup := by
  let f := fun i => decide (i ∈ s)
  have p : (ten.filter f).Perm s := by
    apply (List.perm_ext_iff_of_nodup (by exact (show ten.Nodup by decide).filter _) hs).mpr
    intro x; simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨inTen (sub x hx),hx⟩⟩
  have z := (collect_perm (List.filter_append_perm f ten) u).nodup_iff.mpr h
  rw [collect_app] at z
  exact (collect_perm p u).nodup_iff.mp (List.nodup_append.mp z).1

variable {g : Net} {l : Block} {u p : Slots} {ex : Nat → Nat}
structure Board (g : Net) (l : Block) (u p : Slots) (ex : Nat → Nat) : Prop where
  G : UnitGraph g l
  whole : (collect u ten).Perm l
  order : ∀ i j, i ≤ j → j < 10 → degree g (u i) ≤ degree g (u j)
  ties : ∀ i a b, i < a → a < b → b < 10 → degree g (u a) = degree g (u b) →
    (∀ k, k < i → link g (u k) (u a) = link g (u k) (u b)) →
    link g (u i) (u b) ≤ link g (u i) (u a)
  closed : ∀ i, i < 10 → Closed (zeros g) (u i)
  saving : ∀ i, i < 10 → sum (u i) (deg (zeros g)) + 2 = 2*(u i).length
  offer : ∀ i, i < 10 → Offer g (u i) (ex i) (p (2*i)) (p (2*i+1))
  special : ∀ i, ex i ≤ 1
  unique : ∀ i j, i < 10 → j < 10 → 0 < ex i → 0 < ex j → i = j

theorem in_collect {s : List Nat} {i x : Nat} (hi : i ∈ s) (hx : x ∈ u i) : x ∈ collect u s :=
  List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,hx⟩

theorem create (G : UnitGraph g l) : ∃ u p ex, Board g l u p ex := by
  classical
  obtain ⟨t,b,w,len,trees,cl,bn⟩ := decompose G
  obtain ⟨r,pr,ord⟩ := arrange g (degree g) (b::t)
  let u := atB r
  have nr : r.length = 10 := by rw [pr.length_eq,List.length_cons,len]
  have eq : ten.map u = r := by
    have e := at_range r
    rw [nr] at e
    exact e
  have whole : (collect u ten).Perm l := by
    rw [collect,eq]
    exact pr.flatten.trans (by rw [List.flatten_cons]; exact List.perm_append_comm.trans w)
  have k (i) (hi : i < 10) : u i = b ∨ u i ∈ t := List.mem_cons.mp (pr.subset (at_mem (by omega)))
  have all (i) (hi : i < 10) :
      Closed (zeros g) (u i) ∧ sum (u i) (deg (zeros g)) + 2 = 2*(u i).length := by
    rcases k i hi with z|z
    · rw [z]; exact ⟨cl,bn⟩
    · exact ⟨(trees _ z).1,(trees _ z).2.1⟩
  let ex := fun i => if u i = b then 1 else 0
  have nd := whole.nodup_iff.mpr G.nd
  have choices (i : Nat) : ∃ ab : Block × Block, i < 10 → Offer g (u i) (ex i) ab.1 ab.2 := by
    by_cases hi : i < 10
    · have sub : u i ⊆ l := fun _ hx => whole.subset (in_collect (inTen hi) hx)
      have ni : (u i).Nodup := by
        simpa [collect] using nodup_collect (s:=[i]) nd (by simp) (by simp [hi])
      obtain ⟨a,d,h⟩ := offer G sub ni (ex:=ex i) (by
        intro e
        apply trees
        exact (k i hi).resolve_left (by intro eq; simp [ex,eq] at e))
      exact ⟨(a,d),fun _ => h⟩
    · exact ⟨([],[]),fun h => False.elim (hi h)⟩
  let f i := Classical.choose (choices i)
  let p := fun j => if j%2 = 0 then (f (j/2)).1 else (f (j/2)).2
  refine ⟨u,p,ex,G,whole,fun i j h hj => ord.sorted i j h (by omega),
    fun i a b h s z => ord.ties i a b h s (by omega),fun i h => (all i h).1,
    fun i h => (all i h).2,?_,?_,?_⟩
  · intro i hi
    have h : Offer _ _ _ (f i).1 (f i).2 := Classical.choose_spec (choices i) hi
    simp only [p,show (2*i+1)%2 ≠ 0 by omega,show (2*i)%2 = 0 by omega,
      show 2*i/2=i by omega,show (2*i+1)/2=i by omega,if_true,if_false]
    exact h
  · intro i; unfold ex; split <;> decide
  · intro i j hi hj a d
    have ai : u i = b := by unfold ex at a; split at a <;> simp_all only [Nat.lt_irrefl] <;> assumption
    have aj : u j = b := by unfold ex at d; split at d <;> simp_all only [Nat.lt_irrefl] <;> assumption
    by_cases ne : i = j
    · exact ne
    have h := nodup_collect (s:=[i,j]) nd (by simp [ne]) (by simp [hi,hj])
    simp only [collect,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,ai,aj] at h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b (by intro e; simp [e] at bn)
    exact False.elim ((List.nodup_append.mp h).2.2 x hx x hx rfl)

end Bound.Short
#print axioms Bound.Short.create
