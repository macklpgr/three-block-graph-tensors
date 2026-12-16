import DomTie

/-! # Quantitative control of the nontied vertices and of conflicts -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} [Fintype V] [DecidableEq V]

def ind (S : Finset V) := masked (fun _ => 1) S

theorem sum_masked (x : V → ℝ) (S : Finset V) :
    (∑ i, masked x S i) = ∑ i ∈ S, x i := by
  unfold masked
  rw [← sum_filter]
  simp

theorem dot_masked (u x : V → ℝ) (S : Finset V) :
    dot u (masked x S) = ∑ i ∈ S, u i*x i := by
  rw [← sum_masked (fun i => u i*x i)]
  simp [dot,masked,mul_ite]

theorem dot_ind (u : V → ℝ) (S : Finset V) :
    dot u (ind S) = ∑ i ∈ S, u i := by simp [ind,dot_masked]

namespace Graph
variable {G : Graph V} {M g f : ℝ} {c : V → Bool} {z : V → ℝ}

structure Budget (G : Graph V) (M g : ℝ) (c : V → Bool) (z : V → ℝ) (f : ℝ)
    : Prop extends G.Opt M g c where
  box : HalfCube z
  eq : (G.loss M c).val z = f
  small : f < g/4

theorem Budget.nn (h : G.Budget M g c z f) : 0 ≤ f :=
  ((h.gap.loss_gap c).nonnegative h.positive h.box.cube).trans_eq h.eq

theorem Budget.linear (h : G.Budget M g c z f) : dot (G.delta c) z ≤ 2*f := by
  rw [← h.eq]
  exact (h.gap.loss_gap c).linear h.positive (loss_zero h.best) h.box

theorem Budget.sum (h : G.Budget M g c z f) : (∑ i ∈ (G.tied c)ᶜ, z i) ≤ 2*f/g := by
  apply (le_div_iff₀ h.positive).mpr
  rw [sum_mul]
  refine le_trans ?_ h.linear
  unfold dot
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (G.tied c)ᶜ)
    (fun i _ _ => mul_nonneg (h.delta_nn i) (h.box i).1))
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.delta_ge (mem_compl.mp hi)) (h.box i).1

theorem Budget.single (h : G.Budget M g c z f) {i : V} (hi : i ∉ G.tied c) :
    z i ≤ 2*f/g := (single_le_sum (fun k _ => (h.box k).1) (mem_compl.mpr hi)).trans h.sum

theorem Budget.weighted (h : G.Budget M g c z f) (hg : g ≤ G.total-M) :
    dot G.deg (masked z (G.tied c)ᶜ) ≤ 10*(G.total-M)*f/g := by
  rw [dot_masked]
  have he (i : V) (hi : i ∈ (G.tied c)ᶜ) :
      G.deg i*z i ≤ G.delta c i*z i + G.uncutDeg c i*(4*f/g) := by
    have hu := mul_le_mul_of_nonneg_left (h.single (mem_compl.mp hi)) (G.uncut_nn c i)
    unfold delta
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu]
  have hi := sum_le_sum he
  rw [sum_add_distrib,← sum_mul] at hi
  have hd := sum_le_sum_of_subset_of_nonneg (subset_univ (G.tied c)ᶜ)
    (fun i _ _ => mul_nonneg (h.delta_nn i) (h.box i).1)
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ (G.tied c)ᶜ)
    (fun i _ _ => G.uncut_nn c i)
  rw [G.uncut_total,h.best] at hu
  have hg' := h.positive
  have hf := h.nn
  refine hi.trans ((add_le_add (hd.trans h.linear)
    (mul_le_mul_of_nonneg_right hu (show 0 ≤ 4*f/g by positivity))).trans ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hg hf]

theorem Budget.conflicts (h : G.Budget M g c z f) : g * bil (G.flag c) z z ≤ 4*f := by
  let N := (G.tied c)ᶜ
  let y := clearAt z N
  have hy (i : V) : y i = if i ∈ G.tied c then z i else 0 := by
    simp [y,N,clearAt,ite_not]
  have hs : (∑ i ∈ N, z i) ≤ 1/2 :=
    h.sum.trans ((div_le_iff₀ h.positive).mpr (by linarith only [h.small]))
  have hv : (G.loss M c).val y ≤ 2*f := by
    have hn := (h.gap.loss_gap c).nonnegative h.positive (h.box.cube.clear N)
    have hc := (h.gap.loss_gap c).clear h.positive h.box.cube N (hs.trans (by norm_num))
    rw [h.eq] at hc
    unfold y
    linarith only [mul_le_mul_of_nonneg_right hs hn,hc]
  have hl : dot (G.loss M c).l y = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [hy]
    split
    · exact mul_eq_zero_of_left (mem_tied.mp ‹_›) _
    · exact mul_zero _
  rw [Quad.val,loss_zero h.best,hl,zero_add,zero_add] at hv
  refine le_trans (b:=2*bil (G.signed c) y y) ?_ (by
    change bil (G.signed c) y y ≤ 2*f at hv
    linarith only [hv])
  simp only [bil_expand,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [hy,hy]
  by_cases hi : i ∈ G.tied c
  · by_cases hj : j ∈ G.tied c
    · rw [if_pos hi,if_pos hj,h.tied_signed hi hj]
      rcases (G.nn i j).eq_or_lt with hw|hw
      · have hn : ¬G.conflict c i j := fun e => e.2.2.ne hw
        simp [flag,hn,← hw]
      · have he : G.conflict c i j := ⟨hi,hj,hw⟩
        simp only [flag,if_pos he,one_mul]
        linarith only [mul_le_mul_of_nonneg_right (h.edge he).2
          (mul_nonneg (h.box i).1 (h.box j).1)]
    · simp [flag,conflict,hj]
  · simp [flag,conflict,hi]

#print axioms Budget.weighted
#print axioms Budget.conflicts
end Graph
end Dominant
