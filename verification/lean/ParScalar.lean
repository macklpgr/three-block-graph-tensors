import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Scalar inequalities for the signed ultrametric energy -/
noncomputable section
namespace SignedEnergy

def a := Real.sqrt 2 - 1

def d := 1-a

def A (c : ℝ) := 1-Real.sqrt (1-c)

def B (c : ℝ) := Real.sqrt (1+c)-1

def delta (c : ℝ) := A c - B c

theorem a_sq : a^2 + 2*a = 1 := by
  unfold a
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem a_nn : 0 ≤ a := by
  unfold a
  exact sub_nonneg.mpr (Real.one_le_sqrt.mpr (by norm_num))

theorem a_low : 2/5 < a := by nlinarith only [a_nn,a_sq]

theorem a_high : a < 5/12 := by nlinarith only [a_nn,a_sq]

theorem a_pos : 0 < a := by linarith only [a_low]

theorem a_lt : a < 1 := by linarith only [a_high]

theorem d_low : 7/12 < d := by unfold d; linarith only [a_high]

theorem d_high : d < 3/5 := by unfold d; linarith only [a_low]

theorem d_pos : 0 < d := by linarith only [d_low]

theorem ad : a+d = 1 := by unfold d; ring

theorem d_id : (2-d)*a = d := by unfold d; linarith only [a_sq]

variable {x y : ℝ}

theorem A_id (hx : x ≤ 1) : 2*A x-(A x)^2 = x := by
  unfold A
  linarith only [Real.sq_sqrt (sub_nonneg.mpr hx)]

theorem B_id (hx : 0 ≤ x) : 2*B x+(B x)^2 = x := by
  unfold B
  linarith only [Real.sq_sqrt (show 0 ≤ 1+x by positivity)]

theorem delta_id (hx : 0 ≤ x) (hu : x ≤ 1) : (A x)^2+(B x)^2 = 2*delta x := by
  unfold delta
  linarith only [A_id hu,B_id hx]

theorem B_mono (h : x ≤ y) : B x ≤ B y :=
  sub_le_sub (Real.sqrt_le_sqrt (add_le_add le_rfl h)) le_rfl

theorem B_nn (h : 0 ≤ x) : 0 ≤ B x := by simpa [B] using B_mono h

theorem B_pos (h : 0 < x) : 0 < B x := by
  have he := B_nn h.le
  rcases he.eq_or_lt with e|e
  · have hh := B_id h.le
    rw [← e] at hh
    linarith only [hh,h]
  · exact e

theorem B_bound (h : x ≤ 1) : B x ≤ a := by
  have he : B 1 = a := by unfold B a; norm_num
  exact (B_mono h).trans_eq he

theorem B_inj (hx : 0 ≤ x) (hy : 0 ≤ y) (he : B x = B y) : x=y := by
  rw [← B_id hx,he,B_id hy]

theorem B_sq_mono (hx : 0 ≤ x) (h : x ≤ y) : (B x)^2 ≤ (B y)^2 :=
  pow_le_pow_left₀ (B_nn hx) (B_mono h) 2

theorem B_sq_lip (hx : 0 ≤ x) (h : x ≤ y) (hu : y ≤ 1) :
    d/2*x-(B x)^2 ≤ d/2*y-(B y)^2 := by
  have hh : (2-d)*(B x+B y) ≤ 2*d := by
    have hd : 0 ≤ 2-d := by linarith only [d_high]
    linarith only [mul_le_mul_of_nonneg_left
      (add_le_add (B_bound (h.trans hu)) (B_bound hu)) hd,d_id]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (B_mono h)),
    congrArg (fun z => d*z) (B_id hx),congrArg (fun z => d*z) (B_id (hx.trans h))]

theorem delta_nn (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ delta x := by
  linarith only [delta_id hx hu,sq_nonneg (A x),sq_nonneg (B x)]

theorem B_delta (hx : 0 ≤ x) (hu : x ≤ 1) : (B x)^2 ≤ delta x := by
  have he : B x ≤ A x := sub_nonneg.mp (delta_nn hx hu)
  linarith only [delta_id hx hu,pow_le_pow_left₀ (B_nn hx) he 2]

theorem A_small (hx : 0 ≤ x) (hu : x ≤ 1) : A x ≤ x := by
  unfold A
  linarith only [Real.le_sqrt_of_sq_le (show (1-x)^2 ≤ 1-x by nlinarith only [hx,hu])]

theorem critical (hx : 0 ≤ x) (hu : x ≤ 1) : delta x ≤ B x*(A x+B x) := by
  have he : 0 ≤ delta x := delta_nn hx hu
  have hb := mul_le_mul_of_nonneg_right (B_bound hu) (B_nn hx)
  have hd : delta x ≤ (1+a)*B x := by
    unfold delta
    linarith only [hb,A_small hx hu,B_id hx]
  have hh := pow_le_pow_left₀ he hd 2
  unfold delta at hh
  linarith only [hh,congrArg (fun z => z*(B x)^2) a_sq,delta_id hx hu]

#print axioms B_sq_lip
#print axioms critical
end SignedEnergy
