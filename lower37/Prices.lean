import lower37.ChargeTable
namespace Bound.Short

set_option maxHeartbeats 10000000 in
theorem monotone {x y : Arm} (h : Valid y) (w : x.w = y.w)
    (a : x.a ≤ y.a) (b : x.b ≤ y.b) (c : x.c ≤ y.c) (d : x.d ≤ y.d) (e : x.e ≤ y.e) :
    price x ≤ price y := by
  unfold Valid at h
  unfold price
  rw [w]
  (repeat' first | omega | split)
end Bound.Short
#print axioms Bound.Short.monotone
