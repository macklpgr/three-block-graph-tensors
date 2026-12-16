import DomRegime
import DomTransfer

/-! # Pointwise and summed comparison for the mixed switching rule -/
open Finset
noncomputable section
namespace Dominant

variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {d : V → V → ℝ}

omit [DecidableEq V] in
theorem Graph.score_product (G : Graph V) (u : V → ℝ) :
    G.score (fun i j => u i*u j) = bil G.w u u / 2 := by
  simp only [Graph.score,bil_expand,mul_assoc]

namespace Frame
variable (A : Frame d) (G : Graph V)

def off := masked (A.z G) (G.tied A.c)ᶜ

def on := masked A.u (G.tied A.c)

def cover (i j : V) := (1-sep A.c i j) + (ind (G.tied A.c) i + ind (G.tied A.c) j)

theorem off_nn (i : V) : 0 ≤ A.off G i := by
  unfold off masked
  split
  · exact (A.z_box G i).1
  · exact le_rfl

theorem off_eq {i : V} (hi : i ∉ G.tied A.c) :
    A.off G i = A.v i := by simp [off,masked,hi,z]

theorem cover_bound : G.score (A.cover G) ≤ 5*(G.total-G.cut A.c) := by
  unfold cover
  rw [G.score_add,G.score_sub,G.score_const,G.score_both,dot_ind]
  change G.total*1-G.cut A.c + _ ≤ _
  linarith only [G.tied_total A.c]

theorem uncovered {i j : V} (he : A.cover G i j < 1) :
    A.c i ≠ A.c j ∧ i ∉ G.tied A.c ∧ j ∉ G.tied A.c ∧ A.cover G i j = 0 := by
  by_cases hi : i ∈ G.tied A.c <;> by_cases hj : j ∈ G.tied A.c <;>
    by_cases hc : A.c i = A.c j <;> simp_all [cover,sep,ind,masked] <;> norm_num at he

omit [Fintype V] [DecidableEq V] in
theorem unit_product (i j : V) : 2/A.D * (A.u i*A.u j) ≤ A.u i := by
  have hl : 2*A.u j ≤ A.D := by
    linarith only [A.u_cap j,A.cap_le,A.small,A.large]
  have hd := A.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (A.u_nn i)]

variable {A G} {n : ℝ}

theorem mixed_change (hn : 0 ≤ n) (h : ∀ i ∉ G.tied A.c, A.u i ≤ n) (i : V) :
    A.D*(A.r i-A.z G i) + A.u i ≤ A.on G i + 3*n := by
  by_cases hi : i ∈ G.tied A.c
  · simp only [z,on,masked,if_pos hi]
    linarith only [hn]
  · simp only [z,on,masked,if_neg hi]
    linarith only [h i hi,mul_le_mul_of_nonneg_left (A.change i) A.pos.le,A.Ds i]

theorem mixed_product (hn : 0 ≤ n) (h : ∀ i ∉ G.tied A.c, A.u i ≤ n) (i j : V) :
    2/A.D*(A.u i*A.u j) ≤ 2/A.D*(A.on G i*A.on G j) + n := by
  by_cases hi : i ∈ G.tied A.c
  · by_cases hj : j ∈ G.tied A.c
    · simp [on,masked,hi,hj,hn]
    · simp only [on,masked,if_neg hj,mul_zero,zero_add]
      rw [mul_comm (A.u i)]
      exact (A.unit_product j i).trans (h j hj)
  · simp only [on,masked,if_neg hi,zero_mul,mul_zero,zero_add]
    exact (A.unit_product i j).trans (h i hi)

theorem mixed_edge (hn : 0 ≤ n) (h : ∀ i ∉ G.tied A.c, A.u i ≤ n) (i j : V) :
    d i j ≤ A.D*switchProb A.c (A.z G) i j + 4*A.t*(A.off G i+A.off G j) +
      8*n*A.cover G i j + (A.on G i+A.on G j) + 2/A.D*(A.on G i*A.on G j) := by
  rcases lt_or_ge (A.cover G i j) 1 with he|he
  · obtain ⟨hc,hi,hj,h0⟩ := A.uncovered G he
    rw [A.off_eq G hi,A.off_eq G hj,h0]
    have hu : switchProb A.c (A.z G) i j = switchProb A.c A.v i j := by
      simp [switchProb,z,hi,hj]
    rw [hu]
    simpa [on,masked,hi,hj] using A.opposite' hc
  · have hl := (abs_le.mp (switch_lip A.c A.r_box (A.z_box G) (A.z_r G) i j)).2
    have hx := mul_nonneg A.tn (add_nonneg (A.off_nn G i) (A.off_nn G j))
    linarith only [A.pto_u i j,mul_le_mul_of_nonneg_left hl A.pos.le,
      mixed_change hn h i,mixed_change hn h j,mixed_product hn h i j,
      mul_le_mul_of_nonneg_left he hn,hn,hx]

theorem mixed_sum (hn : 0 ≤ n) (h : ∀ i ∉ G.tied A.c, A.u i ≤ n) (M : ℝ) :
    G.score d ≤ A.D*(M-(G.loss M A.c).val (A.z G)) + 4*A.t*dot G.deg (A.off G) +
      40*n*(G.total-G.cut A.c) + dot G.deg (A.on G) + 1/A.D*bil G.w (A.on G) (A.on G) := by
  have hs := G.score_le (mixed_edge hn h)
  rw [G.score_add,G.score_add,G.score_add,G.score_add,
      G.score_mul,G.score_mul,G.score_both,G.score_mul,G.score_both,
      G.score_mul,G.score_product] at hs
  rw [G.loss_eq]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_left (A.cover_bound G) hn]

#print axioms mixed_sum
end Frame
end Dominant
