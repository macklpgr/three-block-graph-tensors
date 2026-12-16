import DomGraph

/-! # Four-label tests, diameter coordinates and normalized Ptolemy bound -/
open Finset
noncomputable section
namespace Dominant

variable {V : Type}

structure Four (d : V → V → ℝ) : Prop where
  diag : ∀ i, d i i = 0
  sym : ∀ i j, d i j = d j i
  nn : ∀ i j, 0 ≤ d i j
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  ptolemy : ∀ a b i j, d a b*d i j ≤ d a i*d b j + d a j*d b i
  mass : ∀ a b i j (p q z h : ℝ), 0 ≤ p → 0 ≤ q → 0 ≤ z → 0 ≤ h → p+q+z+h = 1 →
    4*(p*q*d a b + p*z*d a i + p*h*d a j + q*z*d b i + q*h*d b j + z*h*d i j) ≤ 1

structure Frame (d : V → V → ℝ) where
  ok : Four d
  a : V
  b : V
  D : ℝ
  t : ℝ
  pair : d a b = D
  diameter : ∀ i j, d i j ≤ D
  param : D = 1-t^2
  tn : 0 ≤ t
  small : t ≤ 1/16

variable {d : V → V → ℝ}

theorem Four.le (h : Four d) (a b : V) : d a b ≤ 1 := by
  have hq := h.mass a b a a (1/2) (1/2) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num)
  linarith only [hq]

theorem Four.diameter [Fintype V] [Nonempty V] (h : Four d) :
    ∃ a b t, 0 ≤ t ∧ d a b = 1-t^2 ∧ ∀ i j, d i j ≤ d a b := by
  obtain ⟨⟨a,b⟩,_,he⟩ := exists_max_image (univ : Finset (V × V))
    (fun p => d p.1 p.2) univ_nonempty
  refine ⟨a,b,Real.sqrt (1-d a b),Real.sqrt_nonneg _,?_,fun i j => he (i,j) (mem_univ _)⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr (h.le a b))]
  ring

def cap (t : ℝ) := t*(1+t)/2

namespace Frame
variable (A : Frame d)

def u (i : V) := (d A.a i + d A.b i - A.D)/2

def c (i : V) := decide (d A.b i < d A.a i)

def r (i : V) := (min (d A.a i) (d A.b i) - A.u i)/A.D

def s (i : V) := A.u i/A.D

def v (i : V) := max 0 (A.r i - 2*A.s i)

theorem large : 7/8 ≤ A.D := by
  rw [A.param]
  linarith only [pow_le_pow_left₀ A.tn A.small 2]

theorem pos : 0 < A.D := (by norm_num : (0:ℝ)<7/8).trans_le A.large

theorem le_one : A.D ≤ 1 := A.pair ▸ A.ok.le _ _

theorem both (i : V) : d A.a i + d A.b i = A.D + 2*A.u i := by unfold u; ring

theorem u_nn (i : V) : 0 ≤ A.u i := by
  have ht := A.ok.triangle A.a i A.b
  rw [A.pair,A.ok.sym i A.b] at ht
  exact div_nonneg (sub_nonneg.mpr ht) (by norm_num)

theorem triple (i : V) {x : ℝ} (hx : 0 ≤ x) :
    4*x*A.u i ≤ x^2+(1+2*x)*A.t^2 := by
  let p := 1/(2*(1+x))
  let z := x/(1+x)
  have hd : 0 < 1+x := by positivity
  have he : p+p+z+0 = 1 := by unfold p z; field_simp; ring
  have ht := A.ok.mass A.a A.b i i p p z 0 (by unfold p; positivity)
    (by unfold p; positivity) (by unfold z; positivity) le_rfl he
  rw [A.pair] at ht
  have hsum := A.both i
  rw [A.param] at hsum ht
  unfold p z at ht
  field_simp at ht
  linarith only [ht,congrArg (fun t => x*t) hsum]

theorem u_cap (i : V) : A.u i ≤ cap A.t := by
  unfold cap
  rcases A.tn.eq_or_lt with e|e
  · have he := A.triple i (A.u_nn i)
    rw [← e] at he ⊢
    nlinarith only [he]
  · apply le_of_mul_le_mul_left _ e
    linarith only [A.triple i A.tn]

theorem cap_le : cap A.t ≤ A.t := by
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left A.small A.tn,A.tn]

theorem Ds (i : V) : A.D*A.s i = A.u i := mul_div_cancel₀ _ A.pos.ne'

theorem s_nn (i : V) : 0 ≤ A.s i := div_nonneg (A.u_nn i) A.pos.le

theorem s_le (i : V) : A.s i ≤ A.t := by
  apply le_of_mul_le_mul_left _ A.pos
  rw [A.Ds]
  refine (A.u_cap i).trans ?_
  unfold cap
  linarith only [mul_le_mul_of_nonneg_right A.large A.tn,
    mul_le_mul_of_nonneg_left A.small A.tn,A.tn]

theorem near (i : V) :
    min (d A.a i) (d A.b i) = A.D*A.r i + A.u i := by
  unfold r
  rw [mul_div_cancel₀ _ A.pos.ne']
  ring

theorem sides (i : V) :
    d A.a i = A.D*(if A.c i then 1-A.r i else A.r i) + A.u i ∧
    d A.b i = A.D*(if A.c i then A.r i else 1-A.r i) + A.u i := by
  have hn := A.near i
  by_cases hi : d A.b i < d A.a i
  · rw [min_eq_right hi.le] at hn
    simp only [c,decide_eq_true hi,↓reduceIte]
    exact ⟨by linarith only [hn,A.both i],hn⟩
  · rw [min_eq_left (le_of_not_gt hi)] at hn
    simp only [c,decide_eq_false hi,Bool.false_eq_true,↓reduceIte]
    exact ⟨hn,by linarith only [hn,A.both i]⟩

theorem s_r (i : V) : A.s i ≤ A.r i := by
  apply le_of_mul_le_mul_left _ A.pos
  rw [A.Ds]
  have ha := A.diameter A.a i
  have hb := A.diameter A.b i
  have hn := A.near i
  rw [min_def] at hn
  split at hn <;> linarith only [ha,hb,hn,A.both i]

theorem r_box : HalfCube A.r := by
  intro i
  refine ⟨(A.s_nn i).trans (A.s_r i),le_of_mul_le_mul_left ?_ A.pos⟩
  have ha := min_le_left (d A.a i) (d A.b i)
  have hb := min_le_right (d A.a i) (d A.b i)
  linarith only [ha,hb,A.near i,A.both i]

theorem v_le (i : V) : A.v i ≤ A.r i :=
  max_le (A.r_box i).1 (sub_le_self _ (by linarith only [A.s_nn i]))

theorem v_box : HalfCube A.v := fun i => ⟨le_max_left _ _,(A.v_le i).trans (A.r_box i).2⟩

theorem change (i : V) : A.r i - A.v i ≤ 2*A.s i :=
  sub_le_comm.mpr (le_max_right _ _)

theorem pto (i j : V) :
    d i j ≤ A.D*(switchProb A.c A.r i j + A.s i + A.s j + 2*A.s i*A.s j) := by
  apply le_of_mul_le_mul_left _ A.pos
  have he := A.ok.ptolemy A.a A.b i j
  rw [A.pair] at he
  refine he.trans_eq ?_
  rw [(A.sides i).1,(A.sides j).2,(A.sides j).1,(A.sides i).2,← A.Ds i,← A.Ds j]
  cases ci : A.c i <;> cases cj : A.c j <;> simp [switchProb,cross,ci,cj] <;> ring

theorem pto_u (i j : V) :
    d i j ≤ A.D*switchProb A.c A.r i j + A.u i + A.u j + 2/A.D*(A.u i*A.u j) := by
  refine (A.pto i j).trans_eq ?_
  rw [← A.Ds i,← A.Ds j]
  have hd := A.pos
  field_simp

#print axioms triple
#print axioms pto_u
end Frame
end Dominant
