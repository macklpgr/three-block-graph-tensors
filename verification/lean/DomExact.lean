import DomSites

/-! # Exact maximum and classification up to labels of zero degree -/
open Finset
noncomputable section
namespace Dominant.Graph
variable {V : Type} [Fintype V] {G : Graph V} {d : V → V → ℝ}
    {A : Frame d} {M g b J F : ℝ} {i j : V}

theorem regime_of_threshold (hg : 0 < g) (hb : g ≤ G.total-M) (hgap : G.CutGap M g)
    (hw : 33554432*(G.total-M)^2/g ≤ G.total) :
    G.Regime M g (G.total-M) ((G.total-M)^2/g) :=
  ⟨hgap,hg,hb,rfl,le_of_eq (mul_div_cancel₀ _ hg.ne').symm,by rwa [← mul_div_assoc]⟩

theorem maximum (hg : 0 < g) (hb : g ≤ G.total-M) (hgap : G.CutGap M g)
    (hw : 33554432*(G.total-M)^2/g ≤ G.total) (hF : G.FreeMax M F) :
    (∃ d : V → V → ℝ, Four d ∧ AllMass d ∧ G.score d = M + F^2/(16*(M-F/2))) ∧
    ∀ d : V → V → ℝ, Four d → G.score d ≤ M + F^2/(16*(M-F/2)) := by
  classical
  exact ⟨(regime_of_threshold hg hb hgap hw).attained hF,
    fun _ hd => upper hg hb hgap hw hF hd⟩

variable [DecidableEq V]

theorem Rigid.label (h : G.Rigid M g b J F A) (hi : 0 < G.deg i) :
    A.Models i (sites A.c (A.frac G) i) := by
  by_cases he : i ∈ A.frac G
  · have hp : 0 < F := by
      rw [← h.weight]
      exact hi.trans_le (single_le_sum (fun k _ => G.deg_nn k) he)
    have ht : 0 < A.t := by
      rw [h.root,radius]
      exact div_pos hp (mul_pos (by norm_num) (h.den h.freeMax))
    rw [sites,if_pos he,Frame.Models]
    exact ⟨ht,h.saturated he hi⟩
  · obtain ⟨hr,hu⟩ := h.outside he
    obtain ⟨hx,hy⟩ := A.sides i
    rw [sites,if_neg he]
    cases hc : A.c i
    · simpa [hc,hr,hu,Site.base,Frame.Models] using hx
    · simpa [hc,hr,hu,Site.base,Frame.Models] using hy

theorem Rigid.table (h : G.Rigid M g b J F A) (hi : 0 < G.deg i) (hj : 0 < G.deg j) :
    d i j = placement A.c (A.frac G) (radius M F) i j := by
  rw [placement,← h.root]
  exact (h.label hi).pair (h.label hj)

/-- This predicate ignores all labels incident only with zero weights. -/
def ThreeSite (G : Graph V) (M F : ℝ) (d : V → V → ℝ) :=
  ∃ c S, G.Free M c S ∧ (∑ i ∈ S, G.deg i) = F ∧
    ∀ i j, 0 < G.deg i → 0 < G.deg j → d i j = placement c S (radius M F) i j

theorem Regime.rigidity (h : G.Regime M g b J) (hF : G.FreeMax M F) (hd : Four d) :
    G.score d = peak M F ↔ G.ThreeSite M F d := by
  constructor
  · intro hs
    have he : M ≤ G.score d := by
      rw [hs]
      exact le_add_of_nonneg_right
        (div_nonneg (sq_nonneg F) (mul_nonneg (by norm_num) (h.den hF).le))
    letI := h.vertices
    obtain ⟨A⟩ := h.frame hd he
    have ha : G.Near M g b J A := ⟨h,he⟩
    have hr := ha.rigid hF hs
    exact ⟨A.c,A.frac G,hr.free,hr.weight,fun _ _ hi hj => hr.table hi hj⟩
  · rintro ⟨c,S,hc,hw,he⟩
    rw [score_active he,hc.placement_score,hw,profile_max (h.den hF)]

theorem rigidity (hg : 0 < g) (hb : g ≤ G.total-M) (hgap : G.CutGap M g)
    (hw : 33554432*(G.total-M)^2/g ≤ G.total) (hF : G.FreeMax M F) (hd : Four d) :
    G.score d = M + F^2/(16*(M-F/2)) ↔
    ∃ c S, G.Free M c S ∧ (∑ i ∈ S, G.deg i) = F ∧ ∀ i j,
      0 < G.deg i → 0 < G.deg j → d i j = placement c S (F/(4*(M-F/2))) i j :=
  (regime_of_threshold hg hb hgap hw).rigidity hF hd

#print axioms maximum
#print axioms rigidity
end Dominant.Graph
