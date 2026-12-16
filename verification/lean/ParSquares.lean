import ParColumn

/-! # Two square completions for the odd case -/
noncomputable section
namespace SignedEnergy
variable {x y S T K L D R X q : ℝ}

theorem symmetric_square (x y : ℝ) :
    a < (x-1)^2 + (y-1)^2 + d*x*y := by
  have h₁ : 0 < 4-d^2 := by nlinarith only [d_pos,d_high]
  have h₂ : (2+d)*a < 2*d := by
    rw [show a=1-d by linarith only [ad]]
    nlinarith only [d_low]
  have hp : 0 ≤ 2+d := by linarith only [d_pos]
  apply lt_of_mul_lt_mul_left _ hp
  linarith only [h₂,sq_nonneg ((2+d)*(x+y)-4),mul_nonneg h₁.le (sq_nonneg (x-y))]

theorem short_slack (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : d*((x-1)^2+(y-1)^2)+2*x*y*D ≤ d*a) : 2*D < d^2 := by
  by_contra! h
  linarith only [he,mul_lt_mul_of_pos_left (symmetric_square x y) d_pos,
    mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)]

def lower (S T L R X x q : ℝ) :=
  d*(x-d)^2 + 2*d*x*(S-q*T) - x^2*(X-2*q*L+q^2*(R+a*d))

theorem Column.lower_small (h : Column S T K L D R X) (hx : 0 ≤ x) (hx' : x ≤ d) :
    d*(x-d)^2 ≤ lower S T L R X x 0 := by
  unfold lower
  linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) h.xn,
    mul_nonneg (mul_nonneg d_pos.le hx) h.kn,congrArg (fun v => d*x*v) h.loss]

theorem Column.lower_id (h : Column S T K L D R X) (hq : D = d*q) (x : ℝ) :
    lower S T L R X x q =
    d*(x-d-x*q)^2 + d*x*K*(1-(1+x)*q) + x^2*(d^2-R)*q^2 +
      x*(x-d+d*q)*(K-2*T) + 2*x^2*q*(L-D+d/2*K) := by
  have he : X = 2*S-K := by linarith only [h.loss]
  rw [lower,he,h.split,hq,show a=1-d by linarith only [ad]]
  ring

theorem Column.lower_strict (h : Column S T K L D R X) (hq : D = d*q) (hs : 2*D < d^2)
    (hx : d < x) (hx' : x ≤ 2) : 0 < lower S T L R X x q := by
  have hn : 0 ≤ q := nonneg_of_mul_nonneg_right (hq ▸ h.dn) d_pos
  have hu : q < 1/3 := by
    apply lt_of_mul_lt_mul_left _ d_pos.le
    linarith only [hs,hq,mul_lt_mul_of_pos_left d_high d_pos,d_pos]
  have ht : 0 ≤ 1-(1+x)*q := by
    linarith only [mul_le_mul_of_nonneg_right hx' hn,hu]
  have hp := d_pos.trans hx
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg d_pos.le hp.le) h.kn) ht
  have h₂ := mul_nonneg (mul_nonneg hp.le (add_nonneg (sub_nonneg.mpr hx.le)
    (mul_nonneg d_pos.le hn))) (sub_nonneg.mpr h.budget)
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ 2*x^2 by positivity) hn)
    (sub_nonneg.mpr h.deep)
  have he : 0 < d*(x-d-x*q)^2 + x^2*(d^2-R)*q^2 := by
    rcases hn.eq_or_lt with e|e
    · rw [← e,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      exact mul_pos d_pos (sq_pos_of_pos (sub_pos.mpr hx))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg d_pos.le (sq_nonneg _))
        (mul_pos (mul_pos (sq_pos_of_pos hp) (sub_pos.mpr (h.short.trans_lt hs))) (sq_pos_of_pos e))
  rw [h.lower_id hq]
  linarith only [he,h₁,h₂,h₃]

#print axioms symmetric_square
#print axioms Column.lower_id
#print axioms Column.lower_strict
end SignedEnergy
