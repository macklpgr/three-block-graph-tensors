import DomTransfer

/-! # Absorption of each conflict against the gap and the transfer slack -/
noncomputable section
namespace Dominant

private theorem root_cross {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : s ≤ 1) :
    Real.sqrt (x*r)*s ≤ Real.sqrt (x*(r*s)) := by
  rw [← mul_assoc,Real.sqrt_mul (mul_nonneg hx hr)]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith only [hs,hu]))
    (Real.sqrt_nonneg _)

private theorem root_pair {x r s t : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hu : x ≤ t^2) :
    Real.sqrt (x*r)*Real.sqrt (x*s) ≤ t*Real.sqrt (x*(r*s)) := by
  rw [← Real.sqrt_mul (mul_nonneg hx hr),show x*r*(x*s) = x*(x*(r*s)) by ring,
    Real.sqrt_mul hx]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left ht).mpr hu) (Real.sqrt_nonneg _)

theorem young {g x y m : ℝ} (hg : 0 < g) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    96*m*Real.sqrt (x*y) ≤ g/32*y + 73728/g*x*m^2 := by
  rw [Real.sqrt_mul hx]
  have he := sq_nonneg (g*Real.sqrt y - 1536*m*Real.sqrt x)
  have h₁ := congrArg (fun z => g^2*z) (Real.sq_sqrt hy)
  have h₂ := congrArg (fun z => m^2*z) (Real.sq_sqrt hx)
  field_simp
  linarith only [he,h₁,h₂]

namespace Frame
variable {V : Type} {d : V → V → ℝ} {A : Frame d} {R g b m : ℝ}

theorem Slack.pair (hs : A.Slack R) (i j : V) :
    A.trim R i*A.trim R j ≤ 4*A.t^2*(A.r i*A.r j) +
      32*A.t*Real.sqrt (A.t*R*(A.r i*A.r j)) := by
  have hi := (A.r_box i).1
  have hj := (A.r_box j).1
  have hr := mul_nonneg A.tn hs.nn
  have hu := (hs.trim_nn i).trans (hs.optimized i)
  have he := mul_le_mul (hs.optimized i) (hs.optimized j) (hs.trim_nn j) hu
  have h₁ := root_cross hr hi hj (A.r_box.cube j).2
  have h₂ := root_cross hr hj hi (A.r_box.cube i).2
  rw [mul_comm (A.r j) (A.r i)] at h₂
  have h₃ := root_pair (s:=A.r j) hr hi A.tn
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hs.le A.tn)
  linarith only [he,h₃,mul_le_mul_of_nonneg_left h₁ A.tn,mul_le_mul_of_nonneg_left h₂ A.tn]

theorem Slack.scale (hs : A.Slack R) (ht : 0 < A.t) :
    1/(2*A.upper R) + 1/A.D ≤ 3/A.t := by
  have hu : 0 < A.upper R := by linarith only [ht,hs.upper_le]
  have h₁ : 1/(2*A.upper R) ≤ 2/A.t := by
    field_simp
    linarith only [hs.upper_le]
  have h₂ : 1/A.D ≤ 1/A.t := one_div_le_one_div_of_le ht
    (by linarith only [A.small,A.large])
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem Slack.absorb (hs : A.Slack R) (ht : 0 < A.t) (hg : 0 < g)
    (hsmall : 1048576*A.t*b ≤ g) (hm : 0 ≤ m) (hmax : m ≤ 4*b) (i j : V) :
    (1/(2*A.upper R)+1/A.D)*(m*A.trim R i*A.trim R j) ≤
      g/16*(A.r i*A.r j) + 73728/g*(A.t*R)*m^2 := by
  have hi := hs.trim_nn i
  have hj := hs.trim_nn j
  have hr := mul_nonneg (A.r_box i).1 (A.r_box j).1
  have he := mul_le_mul_of_nonneg_right (hs.scale ht)
    (mul_nonneg (mul_nonneg hm hi) hj)
  have hk : 3/A.t*(m*A.trim R i*A.trim R j) ≤
      12*A.t*m*(A.r i*A.r j) + 96*m*Real.sqrt (A.t*R*(A.r i*A.r j)) := by
    have hp := mul_le_mul_of_nonneg_left (hs.pair i j) hm
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ht).mpr
    linarith only [hp]
  have hl : 12*A.t*m ≤ g/32 := by
    linarith only [mul_le_mul_of_nonneg_left hmax ht.le,hsmall,hg]
  have hy := young (m:=m) hg (mul_nonneg ht.le hs.nn) hr
  linarith only [he,hk,hy,mul_le_mul_of_nonneg_right hl hr]

#print axioms Slack.absorb
end Frame
end Dominant
