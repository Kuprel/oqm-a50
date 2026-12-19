import lower37.Apply

namespace Bound.Short
variable {l : List V} {g : Net}

def twiceW (w : Nat) := (decide (w = 2)).toNat
def doubles (g : Net) := sum g fun e => twiceW e.w
def plainEnds (g : Net) (x : V) :=
  sum g fun e => if e.w = 0 then hit x e.u + hit x e.v else 0
def smallWeight (g : Net) (x : V) :=
  if plainEnds g x = 0 then 5 - deg g x else 0

theorem port_plain (g : Net) (x : V) :
    plainEnds g x = sum (ports g x) (fun p => (decide (p.2 = 0)).toNat) := by
  rw [ports_add]; apply sum_eq; intro e _
  by_cases w : e.w = 0 <;> simp [w]

theorem triple {α : Type} {s : List α} (h : s.length = 3) : ∃ a b c, s = [a,b,c] := by
  cases s with
  | nil => simp at h
  | cons a s =>
    cases s with
    | nil => simp at h
    | cons b s =>
      cases s with
      | nil => simp at h
      | cons c s =>
        have z := List.eq_nil_of_length_eq_zero (l:=s) (by simp only [List.length_cons] at h; omega)
        exact ⟨_,_,_,by rw [z]⟩

noncomputable def incomingPrice (G : Graph g l) (x : V) (p : Port) := price (arm G x p)
noncomputable def outgoingPrice (G : Graph g l) (x : V) (p : Port) := price (arm G p.1 (x,p.2))

theorem vertex (G : Graph g l) (x : V) (hx : x ∈ l) :
    16 * Bound.load g x + 9 * sum (ports g x) (fun p => twiceW p.2) +
      6 * smallWeight g x + sum (ports g x) (incomingPrice G x) ≤
    30 + sum (ports g x) (outgoingPrice G x) := by
  have dx := G.deg3 x hx
  obtain ⟨p,q,r,e⟩ := triple ((port_deg g x).trans dx)
  have h : (ports g x).Perm [p,q,r] := by rw [e]
  have z := incoming_charge G hx h
  have a := outward G hx h
  have b := outward G hx (rotate h)
  have c := outward G hx (rotate (rotate h))
  have sw : 6 * smallWeight g x =
      if p.2 > 0 ∧ q.2 > 0 ∧ r.2 > 0 then 12 else 0 := by
    simp [smallWeight,dx,port_plain,e]
    (repeat' split) <;> omega
  rw [sw,weights h,e]
  have eq : load (arm G x p) (arm G x q) (arm G x r) = p.2 + q.2 + r.2 := rfl
  have wt (y : Port) : (arm G x y).w = y.2 := rfl
  simp only [left,right,eq,bonus,wt] at z
  simp only [sum_cons,sum_nil,twiceW,incomingPrice,outgoingPrice]
  omega

theorem constant_sum {α : Type} (l : List α) (b : Nat) : sum l (fun _ => b) = b * l.length := by
  induction l <;> simp_all [Nat.mul_succ,Nat.add_comm]

theorem sizes (G : Graph g l) : 3 * l.length = 2 * g.length := by
  have c := count_ends G (fun _ => 1)
  rw [constant_sum,constant_sum] at c; omega

theorem density (G : Graph g l) (wt : mass g = 23) (len : g.length = 39) :
    3 * doubles g + sum l (smallWeight g) ≤ 7 := by
  have h := sum_le (l:=l) (fun x hx => vertex G x hx)
  simp only [linear,factor,constant_sum] at h
  rw [exchange l g (incomingPrice G) G.nd G.ends,exchange l g (outgoingPrice G) G.nd G.ends,
    exchange l g (fun _ p => twiceW p.2) G.nd G.ends] at h
  have z : sum l (Bound.load g) = mass g + mass g := by
    have a := exchange l g (fun _ p => p.2) G.nd G.ends
    simp only [port_load] at a
    rw [a,linear]; rfl
  have rev (e : Edge) :
      incomingPrice G e.u (e.v,e.w) + incomingPrice G e.v (e.u,e.w) =
      outgoingPrice G e.u (e.v,e.w) + outgoingPrice G e.v (e.u,e.w) := Nat.add_comm _ _
  rw [z,sum_eq (l:=g) (fun e _ => rev e),linear] at h
  have := sizes G
  simp only at h
  unfold doubles
  omega

end Bound.Short
#print axioms Bound.Short.density
