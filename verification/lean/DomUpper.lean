import DomOff
import DomOn

/-! # The exact upper bound from four-site tests -/
open Finset
noncomputable section
namespace Dominant

def peak (M F : ℝ) := M + F^2/(16*(M-F/2))

def radius (M F : ℝ) := F/(4*(M-F/2))

def profile (M F t : ℝ) := M + F/2*t - (M-F/2)*t^2

variable {M F t : ℝ}

theorem remainder (h : 0 < M-F/2) (t : ℝ) :
    peak M F - profile M F t = (M-F/2)*(t-radius M F)^2 := by
  unfold peak profile radius
  generalize M-F/2 = k at h ⊢
  field_simp
  ring

theorem profile_le (h : 0 < M-F/2) (t : ℝ) : profile M F t ≤ peak M F :=
  sub_nonneg.mp ((remainder h t).symm ▸ mul_nonneg h.le (sq_nonneg (t-radius M F)))

theorem profile_max (h : 0 < M-F/2) : profile M F (radius M F) = peak M F := by
  have he := remainder h (radius M F)
  simpa using (sub_eq_zero.mp (by simpa using he :
    peak M F - profile M F (radius M F) = 0)).symm

theorem profile_eq (h : 0 < M-F/2) (he : peak M F ≤ profile M F t) : t = radius M F := by
  have he' := remainder h t
  rw [le_antisymm he (profile_le h t),sub_self] at he'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he'.symm).resolve_left h.ne'))

namespace Graph
variable {V : Type} [Fintype V] {G : Graph V} {d : V → V → ℝ}
    {A : Frame d} {g b J R f : ℝ}

structure FreeMax (G : Graph V) (M F : ℝ) : Prop where
  bound : G.FreeBound M F
  att : ∃ c S, G.Free M c S ∧ (∑ i ∈ S, G.deg i) = F

theorem FreeMax.nn (h : G.FreeMax M F) : 0 ≤ F := by
  obtain ⟨_,_,_,rfl⟩ := h.att
  exact sum_nonneg fun i _ => G.deg_nn i

theorem Regime.vertices (h : G.Regime M g b J) : Nonempty V := by
  by_contra! he
  have hh := h.w
  simp [total] at hh

variable [DecidableEq V]

theorem FreeMax.le (h : G.FreeMax M F) : F ≤ 4*(G.total-M) := by
  obtain ⟨_,_,hc,rfl⟩ := h.att
  exact hc.bound

theorem Regime.free_mag (h : G.Regime M g b J) (hF : G.FreeMax M F) : 2*F < M := by
  linarith only [hF.le,h.defic,h.mag,h.bJ,h.jp]

theorem Regime.den (h : G.Regime M g b J) (hF : G.FreeMax M F) : 0 < M-F/2 := by
  linarith only [h.free_mag hF,hF.nn]

theorem Near.strong (h : G.Near M g b J A) (hs : A.Slack R)
    (hF : G.FreeBound M F) (ht : 0 < A.t) (hf : (G.loss M A.c).val (A.z G) = f) :
    G.score d ≤ A.D*M + F*cap A.t + (4194304*J*A.t-F/2)*R - f/4 := by
  have he := h.on_cost hs ht hF hf
  unfold Frame.upper at he
  have hn := h.budget.nn
  rw [hf] at hn
  linarith only [he,h.estimate hs hf,mul_le_mul_of_nonneg_right A.large hn,hn,
    mul_nonneg (mul_nonneg h.jp.le ht.le) hs.nn]

theorem Near.strict (h : G.Near M g b J A) (hs : A.Slack R)
    (hF : G.FreeMax M F) (ht : 0 < A.t) : 4194304*J*A.t < F/2 := by
  have he := h.strong hs hF.bound ht rfl
  rw [A.param] at he
  have hm := mul_le_mul_of_nonneg_left hs.le (mul_nonneg h.jp.le ht.le)
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [h.att,he,hm,h.budget.nn,
    mul_le_mul_of_nonneg_left A.cap_le hF.nn,mul_nonneg hF.nn hs.nn,
    mul_lt_mul_of_pos_right h.mag (sq_pos_of_pos ht)]

theorem Near.zero (h : G.Near M g b J A) (ht : A.t = 0) :
    G.score d ≤ M ∧ (G.loss M A.c).val (A.z G) = 0 := by
  have he := A.comparison G M
  rw [A.param,ht] at he
  have hv := h.bounds.2
  have hz := A.z_compare G M
  rw [ht] at hv hz
  exact ⟨by linarith only [he,(h.gap.loss_gap A.c).nonnegative h.pos A.v_box.cube],
    le_antisymm (by linarith only [hz,hv]) h.budget.nn⟩

theorem Near.profile (h : G.Near M g b J A) (hF : G.FreeMax M F) :
    G.score d ≤ Dominant.profile M F A.t := by
  unfold Dominant.profile
  rcases A.tn.eq_or_lt with ht|ht
  · simpa [← ht] using (h.zero ht.symm).1
  obtain ⟨R,hs⟩ := A.slack_exists
  have he := h.strong hs hF.bound ht rfl
  rw [A.param,cap] at he
  linarith only [he,h.budget.nn,mul_le_mul_of_nonneg_right (h.strict hs hF ht).le hs.nn]

theorem Near.tight (h : G.Near M g b J A) (hF : G.FreeMax M F)
    (he : peak M F ≤ G.score d) (hs : A.Slack R) :
    A.t = radius M F ∧ R = 0 ∧ (G.loss M A.c).val (A.z G) = 0 := by
  have ht := profile_eq (h.den hF) (he.trans (h.profile hF))
  refine ⟨ht,?_⟩
  rcases A.tn.eq_or_lt with ht'|ht'
  · exact ⟨le_antisymm (hs.le.trans ht'.ge) hs.nn,(h.zero ht'.symm).2⟩
  have hu := h.strong hs hF.bound ht' rfl
  have hv := (profile_le (h.den hF) A.t).trans he
  rw [A.param,cap] at hu
  unfold Dominant.profile at hv
  have hr : R = 0 := by
    by_contra! hr
    linarith only [hu,hv,h.budget.nn,
      mul_lt_mul_of_pos_right (h.strict hs hF ht') (lt_of_le_of_ne hs.nn hr.symm)]
  rw [hr] at hu
  exact ⟨hr,le_antisymm (by linarith only [hu,hv]) h.budget.nn⟩

theorem Regime.upper (h : G.Regime M g b J) (hF : G.FreeMax M F) (hd : Four d) :
    G.score d ≤ peak M F := by
  rcases le_total (G.score d) M with he|he
  · refine he.trans (le_add_of_nonneg_right ?_)
    exact div_nonneg (sq_nonneg F) (mul_nonneg (by norm_num) (h.den hF).le)
  letI := h.vertices
  obtain ⟨A⟩ := h.frame hd he
  have ha : G.Near M g b J A := ⟨h,he⟩
  exact (ha.profile hF).trans (profile_le (h.den hF) _)

omit [DecidableEq V] in
theorem upper (hg : 0 < g) (hb : g ≤ G.total-M) (hgap : G.CutGap M g)
    (hw : 33554432*(G.total-M)^2/g ≤ G.total) (hF : G.FreeMax M F) (hd : Four d) :
    G.score d ≤ M + F^2/(16*(M-F/2)) := by
  classical
  have h : G.Regime M g (G.total-M) ((G.total-M)^2/g) :=
    ⟨hgap,hg,hb,rfl,le_of_eq (mul_div_cancel₀ _ hg.ne').symm,by
      rwa [← mul_div_assoc]⟩
  exact h.upper hF hd

#print axioms Near.strong
#print axioms Near.tight
#print axioms upper
end Graph
end Dominant
