import DomAchieve

/-! # At equality, the fractional support is a free set of maximal weight -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {d : V → V → ℝ}
    {A : Frame d} {M g b J F : ℝ} {i j : V}

def Frame.frac (A : Frame d) (G : Graph V) := univ.filter (fun i => 0 < A.z G i)

theorem Frame.mem_frac : i ∈ A.frac G ↔ 0 < A.z G i := by simp [frac]

namespace Graph

structure Rigid (G : Graph V) (M g b J F : ℝ) (A : Frame d)
    : Prop extends G.Near M g b J A where
  freeMax : G.FreeMax M F
  value : G.score d = peak M F
  root : A.t = radius M F
  slack : A.Slack 0
  vanishes : (G.loss M A.c).val (A.z G) = 0

theorem Near.rigid (h : G.Near M g b J A) (hF : G.FreeMax M F)
    (hs : G.score d = peak M F) : G.Rigid M g b J F A := by
  obtain ⟨R,hR⟩ := A.slack_exists
  obtain ⟨ht,rfl,hv⟩ := h.tight hF hs.ge hR
  exact ⟨h,hF,hs,ht,hR,hv⟩

namespace Rigid
theorem tied (h : G.Rigid M g b J F A) : A.frac G ⊆ G.tied A.c := by
  intro i hi
  by_contra hn
  have he := h.budget.single hn
  rw [h.vanishes,mul_zero,zero_div] at he
  exact (Frame.mem_frac.mp hi).not_ge he

theorem free (h : G.Rigid M g b J F A) : G.Free M A.c (A.frac G) := by
  apply h.opt.free h.tied
  intro i hi j hj
  rcases (G.nn i j).eq_or_lt with e|e
  · exact e.symm
  have he : G.conflict A.c i j := ⟨h.tied hi,h.tied hj,e⟩
  let f (i j : V) := G.flag A.c i j*A.z G i*A.z G j
  have hf (i j : V) : 0 ≤ f i j := by
    have hb : 0 ≤ G.flag A.c i j := by unfold flag; split <;> norm_num
    exact mul_nonneg (mul_nonneg hb (A.z_box G i).1) (A.z_box G j).1
  have hp : 0 < f i j := by
    simp only [f,flag,if_pos he,one_mul]
    exact mul_pos (Frame.mem_frac.mp hi) (Frame.mem_frac.mp hj)
  have h₁ : f i j ≤ ∑ k, f i k := single_le_sum (fun k _ => hf i k) (mem_univ j)
  have h₂ : (∑ k, f i k) ≤ ∑ l, ∑ k, f l k :=
    single_le_sum (fun l _ => sum_nonneg fun k _ => hf l k) (mem_univ i)
  have ht := h.budget.conflicts
  rw [h.vanishes,mul_zero,bil_expand] at ht
  exact False.elim ((mul_pos h.pos (hp.trans_le (h₁.trans h₂))).not_ge ht)

theorem outside (h : G.Rigid M g b J F A) (hi : i ∉ A.frac G) :
    A.r i = 0 ∧ A.u i = 0 := by
  have hz : A.z G i = 0 := le_antisymm (not_lt.mp (mt Frame.mem_frac.mpr hi)) (A.z_box G i).1
  by_cases he : i ∈ G.tied A.c
  · rw [Frame.z,if_pos he] at hz
    have hs := le_antisymm ((A.s_r i).trans hz.le) (A.s_nn i)
    exact ⟨hz,by rw [← A.Ds i,hs,mul_zero]⟩
  · rw [Frame.z,if_neg he] at hz
    have hu := h.off_bound h.slack h.vanishes i he
    simp only [zero_div,mul_zero,add_zero] at hu
    have h0 := le_antisymm hu (A.u_nn i)
    have hs : A.s i = 0 := by rw [Frame.s,h0,zero_div]
    exact ⟨by linarith only [hz,hs,A.change i,(A.r_box i).1],h0⟩

theorem inside_score (h : G.Rigid M g b J F A) :
    G.score d ≤ A.D*M + ∑ i ∈ A.frac G, G.deg i*A.u i := by
  have hp (i j : V) (hw : 0 < G.w i j) : A.u i*A.u j = 0 := by
    by_cases hi : i ∈ A.frac G
    · have hj : j ∉ A.frac G := fun hj => hw.ne' (h.free.independent i hi j hj)
      rw [(h.outside hj).2,mul_zero]
    · rw [(h.outside hi).2,zero_mul]
  have he (i j : V) : d i j ≤ A.D*switchProb A.c A.r i j + (A.u i+A.u j) +
      2/A.D*(A.u i*A.u j) := by linarith only [A.pto_u i j]
  have hs := G.score_le he
  rw [G.score_add,G.score_add,G.score_mul,G.score_both,G.score_mul,
    score_congr (k:=fun _ _ => 0) hp,G.score_const,mul_zero,mul_zero,add_zero] at hs
  have he' : A.u = masked A.u (A.frac G) := by
    ext i
    by_cases hi : i ∈ A.frac G
    · exact (if_pos hi).symm
    · exact (h.outside hi).2.trans (if_neg hi).symm
  rw [he',dot_masked] at hs
  have hr := (h.gap.loss_gap A.c).nonnegative h.pos A.r_box.cube
  rw [G.loss_eq] at hr
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (sub_nonneg.mp hr) A.pos.le) le_rfl)

theorem degrees (h : G.Rigid M g b J F A) : (∑ i ∈ A.frac G, G.deg i) ≤ F :=
  h.freeMax.bound _ _ h.free

theorem active (_h : G.Rigid M g b J F A) : 0 ≤ cap A.t := by
  exact (A.u_nn A.a).trans (A.u_cap A.a)

theorem exact_profile (h : G.Rigid M g b J F A) :
    G.score d = A.D*M + F*cap A.t := by
  rw [h.value,A.param,h.root,← profile_max (h.den h.freeMax)]
  unfold Dominant.profile cap
  ring

theorem inner_sum (h : G.Rigid M g b J F A) :
    (∑ i ∈ A.frac G, G.deg i*A.u i) = (∑ i ∈ A.frac G, G.deg i)*cap A.t ∧
    (∑ i ∈ A.frac G, G.deg i)*cap A.t = F*cap A.t := by
  have he := h.inside_score
  rw [h.exact_profile] at he
  have hl := sum_le_sum (s:=A.frac G) fun i _ => mul_le_mul_of_nonneg_left (A.u_cap i)
    (G.deg_nn i)
  rw [← sum_mul] at hl
  have hh := mul_le_mul_of_nonneg_right h.degrees h.active
  exact ⟨by linarith only [he,hl,hh],by linarith only [he,hl,hh]⟩

theorem weight (h : G.Rigid M g b J F A) : (∑ i ∈ A.frac G, G.deg i) = F := by
  rcases A.tn.eq_or_lt with he|he
  · have hh := h.root
    rw [← he,radius] at hh
    have hd := h.den h.freeMax
    have hz := (div_eq_zero_iff.mp hh.symm).resolve_right (by positivity)
    exact le_antisymm h.degrees (hz.trans_le (sum_nonneg fun i _ => G.deg_nn i))
  · exact mul_right_cancel₀ (show cap A.t ≠ 0 by unfold cap; positivity) h.inner_sum.2

theorem saturated (h : G.Rigid M g b J F A) (hi : i ∈ A.frac G) (hd : 0 < G.deg i) :
    A.u i = cap A.t := by
  have he := h.inner_sum.1
  rw [sum_mul] at he
  by_contra hn
  have hlt := sum_lt_sum (s:=A.frac G)
    (fun i _ => mul_le_mul_of_nonneg_left (A.u_cap i) (G.deg_nn i))
    ⟨i,hi,mul_lt_mul_of_pos_left (lt_of_le_of_ne (A.u_cap i) hn) hd⟩
  exact hlt.ne he

#print axioms free
#print axioms weight
#print axioms saturated
end Rigid
end Graph
end Dominant
