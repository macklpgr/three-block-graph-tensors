import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar estimates for the four- and five-label tests

These computations start after the support and matching reductions.
The variable q used below is the enlarged cutoff q_* in the five-label
argument. The two-site estimate also applies at the four-label cutoffs.
-/
namespace MassComparison

theorem two_site_precise (h x y a b m q L d : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hx : x ≤ q)
    (ha : a ≤ m) (hb : b ≤ L)
    (hd : y-x+a-b ≤ d) :
    h*a+(1-h)*b + (h*y+(1-h)*x)*(1-(h*y+(1-h)*x)) - h*(1-h)*d
      ≤ (1/4+m)*h^2 + (1-h)*q + (1-h^2)*L := by
  have h' := sub_nonneg.mpr h1
  linarith only [sq_nonneg (h*y+(1-h)*x-h/2),
    mul_nonneg (mul_nonneg h0 h') (sub_nonneg.mpr hd),
    mul_nonneg (sq_nonneg h) (sub_nonneg.mpr ha),
    mul_nonneg h' (sub_nonneg.mpr hx),
    mul_nonneg (mul_nonneg h' (show 0 ≤ 1+h by linarith)) (sub_nonneg.mpr hb)]

/-- One low label of mass 1-h. Keep that factor in the height error. -/
theorem two_site (h x y a b m q L d : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hx : x ≤ q)
    (ha : a ≤ m) (hb : b ≤ L) (hl : 0 ≤ L)
    (hd : y-x+a-b ≤ d) :
    h*a+(1-h)*b + (h*y+(1-h)*x)*(1-(h*y+(1-h)*x)) - h*(1-h)*d
      ≤ (1/4+m)*h^2 + (1-h)*q + 3*(1-h)*L := by
  linarith only [two_site_precise h x y a b m q L d h0 h1 hx ha hb hd,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ 2-h by linarith)) hl]

/-- The distance to an unrestricted label, summed over the pair. -/
theorem pair_cross (s x a L q d r : ℝ)
    (hp : s-2*q ≤ d) (ht : d ≤ r) (hr : 2*x-s+2*a-2*L ≤ r) :
    x-q+a-L ≤ r := by
  linarith

/-- z is the mass at each endpoint, s is the sum of their coordinates,
    and b is the sum of their heights. The third label is unrestricted. -/
theorem pair_high (z s x a b m L q d r : ℝ)
    (hz : 0 ≤ z) (hu : 0 ≤ 1-2*z) (ha : a ≤ m)
    (hb : b ≤ 2*L) (hl : 0 ≤ L) (hm : 0 ≤ m)
    (hp : s-2*q ≤ d) (hr : x-q+a-L ≤ r) :
    let t := z*s+(1-2*z)*x
    (1-2*z)*a+z*b + t*(1-t) - (z^2*d+z*(1-2*z)*r)
      ≤ (1/4+m)*(1-z)^2 + z*q + 3*z*L := by
  dsimp only
  have hz' : 0 ≤ 1-z := by linarith
  linarith only [sq_nonneg (z*s+(1-2*z)*x-(1-z)/2),
    mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg hz hu) (sub_nonneg.mpr hr),
    mul_nonneg hz (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg hu hz') (sub_nonneg.mpr ha),
    mul_nonneg (sq_nonneg z) hl,
    mul_nonneg (mul_nonneg hz hz') hm]

/-- The low label and the matched pair are oriented towards the same end. -/
theorem pair_near (z s x q d r : ℝ)
    (hz : 0 ≤ z) (hu : 0 ≤ 1-2*z)
    (hp : s-2*q ≤ d) (hx : x ≤ q) (ht : d ≤ r) :
    let t := z*s+(1-2*z)*x
    t*(1-t)-(z^2*d+z*(1-2*z)*r) ≤ z^2/4+(1-z)*q := by
  dsimp only
  have hr : s-2*q+(x-q) ≤ r := by linarith
  linarith only [sq_nonneg (z*s+(1-2*z)*x-z/2),
    mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg hz hu) (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg (1-2*z)) (sub_nonneg.mpr hx)]

/-- The low label is oriented towards the other end. -/
theorem pair_far (z s x q d r : ℝ)
    (hz : 0 ≤ z) (hu : 0 ≤ 1-2*z) (hq : 0 ≤ q)
    (hp : s-2*q ≤ d) (hx : 1-x ≤ q) (ht : 2*x-s ≤ r) :
    let t := z*s+(1-2*z)*x
    t*(1-t)-(z^2*d+z*(1-2*z)*r) ≤ z^2/4+(1-z)*q := by
  dsimp only
  have hr : 1-s+x-3*q ≤ r := by linarith
  linarith only [sq_nonneg (z*s+(1-2*z)*x-(1-2*z+z/2)),
    mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg hz hu) (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg (1-2*z)) (sub_nonneg.mpr hx)]

#print axioms two_site_precise
#print axioms two_site
#print axioms pair_cross
#print axioms pair_high
#print axioms pair_near
#print axioms pair_far
end MassComparison
