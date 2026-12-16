import DomAbsorb
import DomMixed
import DomIndep

/-! # Cost of the tied coordinates -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {d : V → V → ℝ}
    {A : Frame d} {M g b J R f F : ℝ}

namespace Frame.Slack
omit [DecidableEq V] [Fintype V] in
theorem product_loss (h : A.Slack R) (i j : V) :
    A.u i*A.u j ≤ A.trim R i*A.trim R j + A.D*16*A.t*R := by
  have ha := mul_le_mul_of_nonneg_right (A.trim_loss R i) (A.u_nn j)
  have hb := mul_le_mul_of_nonneg_left (A.trim_loss R j) (h.trim_nn i)
  have hp : A.u j + A.trim R i ≤ A.D := by
    linarith only [A.u_cap i,A.u_cap j,A.cap_le,h.trim_le i,A.small,A.large]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hp (mul_nonneg A.tn h.nn)]

theorem ordered (h : A.Slack R) (G : Graph V) (i j : V) :
    G.w i j*A.on G i*A.on G j ≤ G.penalty A.c i j*A.trim R i*A.trim R j +
      A.D*16*A.t*R*(G.w i j*ind (G.tied A.c) i) := by
  have hp := mul_nonneg (mul_nonneg (mul_nonneg A.pos.le (by norm_num : (0:ℝ) ≤ 16))
    A.tn) h.nn
  by_cases hi : i ∈ G.tied A.c
  · by_cases hj : j ∈ G.tied A.c
    · simp only [on,ind,masked,if_pos hi,if_pos hj,mul_one]
      have hx := mul_le_mul_of_nonneg_right (Graph.penalty_ge hi hj)
        (mul_nonneg (h.trim_nn i) (h.trim_nn j))
      linarith only [hx,mul_le_mul_of_nonneg_left (h.product_loss i j) (G.nn i j)]
    · simp only [on,ind,masked,if_neg hj,if_pos hi,mul_zero,mul_one]
      exact add_nonneg (mul_nonneg (mul_nonneg (G.penalty_nn _ _ _) (h.trim_nn i))
        (h.trim_nn j)) (mul_nonneg hp (G.nn _ _))
  · simp only [on,ind,masked,if_neg hi,mul_zero,zero_mul,add_zero]
    exact mul_nonneg (mul_nonneg (G.penalty_nn _ _ _) (h.trim_nn i)) (h.trim_nn j)

theorem product (h : A.Slack R) (G : Graph V) :
    1/A.D*bil G.w (A.on G) (A.on G) ≤
      1/A.D*bil (G.penalty A.c) (A.trim R) (A.trim R) + 64*(G.total-G.cut A.c)*A.t*R := by
  have hs := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h.ordered G i j
  have he : (∑ i, ∑ j, G.w i j * ind (G.tied A.c) i) =
      ∑ i ∈ G.tied A.c, G.deg i := by
    simp only [← sum_mul]
    exact dot_ind G.deg _
  have he' : (∑ i, ∑ j, G.w i j * ind (G.tied A.c) i) ≤ 4*(G.total-G.cut A.c) :=
    he.trans_le (G.tied_total _)
  simp only [sum_add_distrib,← mul_sum] at hs
  rw [bil_expand,bil_expand]
  rw [one_div,inv_mul_eq_div,inv_mul_eq_div,div_add' _ _ _ A.pos.ne']
  apply (div_le_div_iff_of_pos_right A.pos).mpr
  linarith only [hs,mul_le_mul_of_nonneg_left he' (mul_nonneg (mul_nonneg A.pos.le A.tn) h.nn)]

theorem linear (h : A.Slack R) (G : Graph V) :
    dot G.deg (A.on G) ≤ dot G.deg (masked (A.trim R) (G.tied A.c)) +
      64*(G.total-G.cut A.c)*A.t*R := by
  have he (i : V) (_ : i ∈ G.tied A.c) :
      G.deg i*A.u i ≤ G.deg i*A.trim R i + G.deg i*(16*A.t*R) := by
    linarith only [mul_le_mul_of_nonneg_left (A.trim_loss R i) (G.deg_nn i)]
  have hs := sum_le_sum he
  rw [sum_add_distrib,← sum_mul] at hs
  rw [on,dot_masked,dot_masked]
  linarith only [hs,mul_le_mul_of_nonneg_right (G.tied_total A.c) (mul_nonneg A.tn h.nn)]
end Frame.Slack

namespace Graph.Near

theorem pay_edge (h : G.Near M g b J A) (hs : A.Slack R) (ht : 0 < A.t)
    (i j : V) :
    (1/(2*A.upper R)+1/A.D)*(G.penalty A.c i j*A.trim R i*A.trim R j) ≤
      g/16*(G.flag A.c i j*A.z G i*A.z G j) + 73728/g*(A.t*R)*(G.penalty A.c i j)^2 := by
  by_cases he : G.conflict A.c i j
  · have hm := G.penalty_max A.c i j
    rw [h.opt.best,h.defic] at hm
    simp only [flag,if_pos he,one_mul,Frame.z,if_pos he.1,if_pos he.2.1]
    exact hs.absorb ht h.pos h.tiny (G.penalty_nn _ _ _) hm i j
  · simp [penalty,flag,he]

theorem pay_sum (h : G.Near M g b J A) (hs : A.Slack R) (ht : 0 < A.t)
    (hf : (G.loss M A.c).val (A.z G) = f) :
    (1/(2*A.upper R)+1/A.D)*bil (G.penalty A.c) (A.trim R) (A.trim R) ≤
      f/4 + 1179648*J*A.t*R := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => h.pay_edge hs ht i j
  simp only [sum_add_distrib,← mul_sum] at hh
  have he := h.budget.conflicts
  rw [hf,bil_expand] at he
  have hu := G.penalty_sq A.c
  rw [h.opt.best,h.defic] at hu
  have hg := h.pos
  have hr := hs.nn
  have hk : 73728/g*(A.t*R)*(∑ i, ∑ j, (G.penalty A.c i j)^2) ≤ 1179648*J*A.t*R := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 73728/g*(A.t*R))).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.sq hr]
  rw [bil_expand]
  linarith only [hh,he,hk]

theorem on_cost (h : G.Near M g b J A) (hs : A.Slack R) (ht : 0 < A.t)
    (hF : G.FreeBound M F) (hf : (G.loss M A.c).val (A.z G) = f) :
    dot G.deg (A.on G) + 1/A.D*bil G.w (A.on G) (A.on G) ≤
      F*A.upper R + f/4 + 1179776*J*A.t*R := by
  have hu : 0 < A.upper R := by linarith only [ht,hs.upper_le]
  have hi := h.opt.independent_bound hF hu hs.trim_box
  have hl := hs.linear G
  have hp := hs.product G
  rw [h.opt.best,h.defic] at hp hl
  linarith only [hi,hl,hp,h.pay_sum hs ht hf,
    mul_le_mul_of_nonneg_right h.bJ (mul_nonneg ht.le hs.nn)]

#print axioms pay_sum
#print axioms on_cost
end Graph.Near
end Dominant
