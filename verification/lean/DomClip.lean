import DomMetric

/-! # Clipping and deterministic comparison with a cut -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} {x y : V → ℝ}

theorem switch_lip (c : V → Bool) (hx : HalfCube x) (hy : HalfCube y)
    (hle : ∀ k, y k ≤ x k) (i j : V) :
    |switchProb c x i j - switchProb c y i j| ≤ x i-y i+(x j-y j) := by
  have h₁ : cross (y i) (y j) ≤ cross (x i) (x j) := by
    unfold cross
    linarith only [mul_le_mul_of_nonneg_left (hx j).2 (sub_nonneg.mpr (hle i)),
      mul_le_mul_of_nonneg_left (hy i).2 (sub_nonneg.mpr (hle j))]
  have h₂ : cross (x i) (x j) - cross (y i) (y j) ≤ x i-y i+(x j-y j) := by
    unfold cross
    linarith only [mul_le_mul (hle i) (hle j) (hy j).1 (hx i).1]
  unfold switchProb
  split <;> exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩

theorem cross_hi (hx : HalfCube x) (i j : V) : cross (x i) (x j) ≤ 1/2 := by
  unfold cross
  linarith only [mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hx j).2)]

theorem cross_lo (hx : HalfCube x) (i j : V) : (x i+x j)/2 ≤ cross (x i) (x j) := by
  unfold cross
  linarith only [mul_le_mul_of_nonneg_left (hx i).2 (hx j).1,
    mul_le_mul_of_nonneg_left (hx j).2 (hx i).1]

namespace Frame
variable {d : V → V → ℝ} (A : Frame d)

theorem saved (i : V) : A.s i ≤ A.r i - A.v i := by
  unfold v
  exact le_sub_comm.mpr (max_le (sub_nonneg.mpr (A.s_r i))
    (by linarith only [A.s_nn i]))

theorem spent {i : V} (hi : 0 < A.v i) : A.r i - A.v i = 2*A.s i := by
  unfold v at hi ⊢
  rw [max_eq_right (by rcases lt_max_iff.mp hi with h|h; exact False.elim (lt_irrefl _ h); exact h.le)]
  ring

theorem absorb {i j : V} (hi : 0 < A.v i) :
    2*(A.r i-A.v i)*(A.r j-A.v j) + 2*A.s i*A.s j ≤ A.s i := by
  rw [A.spent hi]
  linarith only [mul_le_mul_of_nonneg_left (A.change j) (A.s_nn i),
    mul_le_mul_of_nonneg_left ((A.s_le j).trans A.small) (A.s_nn i),A.s_nn i]

theorem opposite {i j : V} (hc : A.c i ≠ A.c j) :
    d i j ≤ A.D*(switchProb A.c A.v i j + 4*A.t*(A.v i+A.v j)) := by
  rcases (A.v_box i).1.eq_or_lt with hi|hi
  · rcases (A.v_box j).1.eq_or_lt with hj|hj
    · simpa [switchProb,cross,hc,← hi,← hj] using A.diameter i j
    · refine (A.pto i j).trans (mul_le_mul_of_nonneg_left ?_ A.pos.le)
      simp only [switchProb,if_neg hc,cross]
      linarith only [A.saved i,A.spent hj,A.absorb (j:=i) hj,
        mul_le_mul_of_nonneg_right ((A.change i).trans
          (mul_le_mul_of_nonneg_left (A.s_le i) (by norm_num))) (A.v_box j).1,
        mul_le_mul_of_nonneg_right ((A.change j).trans
          (mul_le_mul_of_nonneg_left (A.s_le j) (by norm_num))) (A.v_box i).1]
  · refine (A.pto i j).trans (mul_le_mul_of_nonneg_left ?_ A.pos.le)
    simp only [switchProb,if_neg hc,cross]
    linarith only [A.saved j,A.spent hi,A.absorb (j:=j) hi,
      mul_le_mul_of_nonneg_right ((A.change i).trans
        (mul_le_mul_of_nonneg_left (A.s_le i) (by norm_num))) (A.v_box j).1,
      mul_le_mul_of_nonneg_right ((A.change j).trans
        (mul_le_mul_of_nonneg_left (A.s_le j) (by norm_num))) (A.v_box i).1]

theorem opposite' {i j : V} (hc : A.c i ≠ A.c j) :
    d i j ≤ A.D*switchProb A.c A.v i j + 4*A.t*(A.v i+A.v j) := by
  have hp := mul_nonneg (show 0 ≤ 4*A.t by linarith only [A.tn])
    (add_nonneg (A.v_box i).1 (A.v_box j).1)
  have he := A.opposite hc
  rw [mul_add] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left hp A.le_one))

theorem clipped (i j : V) :
    d i j ≤ A.D*(switchProb A.c A.v i j + 16*A.t*(1-switchProb A.c A.v i j)) := by
  by_cases hc : A.c i = A.c j
  · refine (A.pto i j).trans (mul_le_mul_of_nonneg_left ?_ A.pos.le)
    have he := (abs_le.mp (switch_lip A.c A.r_box A.v_box A.v_le i j)).2
    have hlu : 1/2 ≤ 1-switchProb A.c A.v i j := by
      rw [switchProb,if_pos hc]
      linarith only [cross_hi A.v_box i j]
    linarith only [he,A.change i,A.change j,A.s_le i,A.s_le j,
      mul_le_mul_of_nonneg_right ((A.s_le i).trans A.small) (A.s_nn j),
      mul_le_mul_of_nonneg_left hlu A.tn,A.tn]
  · refine (A.opposite hc).trans (mul_le_mul_of_nonneg_left ?_ A.pos.le)
    rw [switchProb,if_neg hc]
    linarith only [mul_le_mul_of_nonneg_left (cross_lo A.v_box i j) A.tn,
      mul_nonneg A.tn (add_nonneg (A.v_box i).1 (A.v_box j).1)]

theorem comparison [Fintype V] (G : Graph V) (M : ℝ) :
    G.score d ≤ A.D*(M+16*A.t*(G.total-M)-(1-16*A.t)*(G.loss M A.c).val A.v) := by
  have hs := G.score_le A.clipped
  rw [G.score_mul,G.score_add,G.score_mul,G.score_sub,G.score_const,mul_one] at hs
  rw [G.loss_eq]
  exact hs.trans_eq (by ring)

#print axioms clipped
#print axioms comparison
end Frame
end Dominant
