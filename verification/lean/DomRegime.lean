import DomClip
import DomLoss

/-! # A small relative deficit forces the modal cut to be optimal -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {d : V → V → ℝ}
    {M g b J : ℝ} {A : Frame d}

namespace Graph
structure Regime (G : Graph V) (M g b J : ℝ) : Prop where
  gap : G.CutGap M g
  pos : 0 < g
  le : g ≤ b
  defic : G.total-M = b
  sq : b^2 ≤ g*J
  big : 33554432*J ≤ G.total

structure Near (G : Graph V) (M g b J : ℝ) (A : Frame d)
    : Prop extends G.Regime M g b J where
  att : M ≤ G.score d

omit [DecidableEq V] in
theorem Regime.bp (h : G.Regime M g b J) : 0 < b := h.pos.trans_le h.le

omit [DecidableEq V] in
theorem Regime.bJ (h : G.Regime M g b J) : b ≤ J := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [h.sq,mul_le_mul_of_nonneg_right h.le h.bp.le]

omit [DecidableEq V] in
theorem Regime.jp (h : G.Regime M g b J) : 0 < J := h.bp.trans_le h.bJ

omit [DecidableEq V] in
theorem Regime.w (h : G.Regime M g b J) : 0 < G.total :=
  (mul_pos (by norm_num) h.jp).trans_le h.big

omit [DecidableEq V] in
theorem Regime.mag (h : G.Regime M g b J) : 12582912*J < M := by
  linarith only [h.big,h.bJ,h.defic,h.jp]

omit [DecidableEq V] in
theorem Regime.half (h : G.Regime M g b J) : G.total ≤ 2*M := by
  linarith only [h.big,h.bJ,h.defic,h.jp]

omit [DecidableEq V] in
theorem Regime.tbound (h : G.Regime M g b J) {t : ℝ}
    (ht : G.total*t^2 ≤ b) : t ≤ 1/128 := by
  by_contra! he
  have hl : (1/128:ℝ)^2 < t^2 := by nlinarith only [he]
  linarith only [ht,mul_lt_mul_of_pos_left hl h.w,h.big,h.bJ,h.jp]

omit [DecidableEq V] in
theorem score_diameter {D : ℝ} (G : Graph V) (hd : ∀ i j, d i j ≤ D) :
    G.score d ≤ G.total*D := (G.score_le hd).trans_eq (G.score_const _)

omit [DecidableEq V] in
theorem Regime.frame [Nonempty V] (h : G.Regime M g b J) (hd : Four d)
    (hs : M ≤ G.score d) : Nonempty (Frame d) := by
  obtain ⟨a,a',t,ht,he,hmax⟩ := hd.diameter
  have hm := hs.trans (G.score_diameter hmax)
  rw [he] at hm
  have hu := h.tbound (t:=t) (by linarith only [hm,h.defic])
  exact ⟨⟨hd,a,a',d a a',t,rfl,hmax,he,ht,hu.trans (by norm_num)⟩⟩

omit [DecidableEq V] in
theorem Near.small (h : G.Near M g b J A) : A.t ≤ 1/128 := by
  have hm := h.att.trans (G.score_diameter A.diameter)
  rw [A.param] at hm
  exact h.tbound (by linarith only [hm,h.defic])

theorem Near.bounds (h : G.Near M g b J A) :
    A.t*G.total ≤ 32*b ∧ (G.loss M A.c).val A.v ≤ 19*A.t*b := by
  let x := (G.loss M A.c).val A.v
  have he := h.att.trans (A.comparison G M)
  rw [h.defic] at he
  have hn : 0 ≤ x := (h.gap.loss_gap _).nonnegative h.pos A.v_box.cube
  have hd := mul_le_of_le_one_left (mul_nonneg A.tn h.bp.le) A.le_one
  have hi := congrArg (fun t => t*M) A.param
  have ht : 6/7 ≤ A.D*(1-16*A.t) := by
    have hh : 1-1/16384 ≤ A.D := by
      rw [A.param]
      linarith only [pow_le_pow_left₀ A.tn h.small 2]
    exact le_trans (by norm_num : (6:ℝ)/7 ≤ (1-1/16384)*(7/8))
      (mul_le_mul hh (by linarith only [h.small]) (by norm_num) A.pos.le)
  have hb : M*A.t^2 + 6/7*x ≤ 16*A.t*b := by
    have hp := mul_le_mul_of_nonneg_right ht hn
    unfold x at hp ⊢
    linarith only [he,hd,hi,hp]
  have hw := mul_le_mul_of_nonneg_right h.half (sq_nonneg A.t)
  constructor
  · rcases A.tn.eq_or_lt with ht|ht
    · rw [← ht,zero_mul]; linarith only [h.bp]
    · apply le_of_mul_le_mul_left _ ht
      linarith only [hb,hn,hw]
  · change x ≤ _
    linarith only [hb,hw,mul_nonneg h.w.le (sq_nonneg A.t),mul_nonneg A.tn h.bp.le]

theorem Near.tiny (h : G.Near M g b J A) : 1048576*A.t*b ≤ g := by
  apply le_of_mul_le_mul_left _ h.w
  linarith only [mul_le_mul_of_nonneg_right h.bounds.1 h.bp.le,
    mul_le_mul_of_nonneg_left h.big h.pos.le,h.sq]

theorem Near.opt (h : G.Near M g b J A) : G.Opt M g A.c := by
  refine ⟨h.gap,h.pos,h.gap.modal h.pos A.v_box ?_⟩
  linarith only [h.bounds.2,h.tiny,h.pos]

end Graph

namespace Frame
def z (A : Frame d) (G : Graph V) (i : V) := if i ∈ G.tied A.c then A.r i else A.v i

theorem v_z (A : Frame d) (G : Graph V) (i : V) : A.v i ≤ A.z G i := by
  unfold z; split
  · exact A.v_le i
  · exact le_rfl

theorem z_r (A : Frame d) (G : Graph V) (i : V) : A.z G i ≤ A.r i := by
  unfold z; split
  · exact le_rfl
  · exact A.v_le i

theorem z_box (A : Frame d) (G : Graph V) : HalfCube (A.z G) :=
  fun i => ⟨(A.v_box i).1.trans (A.v_z G i),(A.z_r G i).trans (A.r_box i).2⟩

theorem z_change (A : Frame d) (G : Graph V) (i : V) :
    A.z G i - A.v i ≤ 2*A.t*ind (G.tied A.c) i := by
  by_cases hi : i ∈ G.tied A.c
  · simp only [z,ind,masked,if_pos hi,mul_one]
    exact (A.change i).trans (mul_le_mul_of_nonneg_left (A.s_le i) (by norm_num))
  · simp [z,ind,masked,hi]

theorem z_compare (A : Frame d) (G : Graph V) (M : ℝ) :
    (G.loss M A.c).val (A.z G) ≤ (G.loss M A.c).val A.v + 8*A.t*(G.total-G.cut A.c) := by
  have he (i j : V) : switchProb A.c A.v i j ≤ switchProb A.c (A.z G) i j +
      2*A.t*(ind (G.tied A.c) i + ind (G.tied A.c) j) := by
    have hu := (abs_le.mp (switch_lip A.c (A.z_box G) A.v_box (A.v_z G) i j)).1
    linarith only [hu,A.z_change G i,A.z_change G j]
  have hs := G.score_le he
  rw [G.score_add,G.score_mul,G.score_both,dot_ind] at hs
  rw [G.loss_eq,G.loss_eq]
  linarith only [hs,mul_le_mul_of_nonneg_left (G.tied_total A.c) A.tn]
end Frame

theorem Graph.Near.budget (h : G.Near M g b J A) :
    G.Budget M g A.c (A.z G) ((G.loss M A.c).val (A.z G)) := by
  refine ⟨h.opt,A.z_box G,rfl,?_⟩
  have he := A.z_compare G M
  rw [h.opt.best,h.defic] at he
  linarith only [he,h.tiny,h.pos,h.bounds.2]

#print axioms Graph.Regime.frame
#print axioms Graph.Near.budget
end Dominant
