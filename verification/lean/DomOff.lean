import DomMixed

/-! # Cost of the nontied coordinates -/
open Finset
noncomputable section
namespace Dominant.Graph

variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {d : V → V → ℝ}
    {A : Frame d} {M g b J R f : ℝ}

theorem Near.off_bound (h : G.Near M g b J A) (hs : A.Slack R)
    (hf : (G.loss M A.c).val (A.z G) = f) (i : V) (hi : i ∉ G.tied A.c) :
    A.u i ≤ f/(256*b) + 16384*b*A.t*R/g := by
  have hg := h.pos
  have hb := h.bp
  let l := g/(4096*b)
  have hp : 0 < l := by unfold l; positivity
  have hl : l ≤ 1/4096 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h.le])
  have ht : A.t ≤ l := (le_div_iff₀ (by positivity)).mpr (by linarith only [h.tiny,hg])
  have hv := h.budget.single hi
  rw [hf,Frame.z,if_neg hi] at hv
  refine (hs.nontied i hp ht hl).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8*l)) le_rfl).trans_eq ?_)
  unfold l
  field_simp
  ring

theorem Near.off_cost (h : G.Near M g b J A)
    (hf : (G.loss M A.c).val (A.z G) = f) : 4*A.t*dot G.deg (A.off G) ≤ f/16 := by
  have he := h.budget.weighted (by rw [h.defic]; exact h.le)
  have hn := h.budget.nn
  rw [hf] at hn
  rw [hf,h.defic] at he
  refine (mul_le_mul_of_nonneg_left he (by linarith only [A.tn] : 0 ≤ 4*A.t)).trans ?_
  have hg := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.tiny hn,mul_nonneg hg.le hn]

theorem Near.estimate (h : G.Near M g b J A) (hs : A.Slack R)
    (hf : (G.loss M A.c).val (A.z G) = f) :
    G.score d ≤ A.D*(M-f) + 7/32*f + 655360*J*A.t*R +
      dot G.deg (A.on G) + 1/A.D*bil G.w (A.on G) (A.on G) := by
  have hg := h.pos
  have hb := h.bp
  have ht := A.tn
  have hr := hs.nn
  have hn := h.budget.nn
  rw [hf] at hn
  have hq : 40*(f/(256*b) + 16384*b*A.t*R/g)*b ≤ 5/32*f + 655360*J*A.t*R := by
    rw [mul_add,add_mul]
    have he : 40*(f/(256*b))*b = 5/32*f := by field_simp; ring
    rw [he]
    apply add_le_add le_rfl
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.sq (mul_nonneg ht hr)]
  have hh := Frame.mixed_sum (by positivity) (h.off_bound hs hf) M
  rw [hf,h.opt.best,h.defic] at hh
  linarith only [hh,h.off_cost hf,hq]

#print axioms Near.estimate
end Dominant.Graph
