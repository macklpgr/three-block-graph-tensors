import DomRound

/-! # Weighted cuts, flipped coordinates and their exact quadratic deficit -/
open Finset
noncomputable section
namespace Dominant

structure Graph (V : Type) where
  w : V → V → ℝ
  diag : ∀ i, w i i = 0
  sym : ∀ i j, w i j = w j i
  nn : ∀ i j, 0 ≤ w i j

def cross (x y : ℝ) := x+y-2*x*y

def sep {V : Type} (c : V → Bool) (i j : V) := if c i = c j then (0:ℝ) else 1

def switchProb {V : Type} (c : V → Bool) (x : V → ℝ) (i j : V) :=
  if c i = c j then cross (x i) (x j) else 1-cross (x i) (x j)

def flip {V : Type} (c : V → Bool) (x : V → ℝ) (i : V) :=
  if x i = 1 then !(c i) else c i

theorem switch_corner {V : Type} (c : V → Bool) {x : V → ℝ} (hx : Corner x) :
    switchProb c x = sep (flip c x) := by
  ext i j
  rcases hx i with hi|hi <;> rcases hx j with hj|hj <;>
    cases ci : c i <;> cases cj : c j <;> norm_num [switchProb,sep,flip,cross,hi,hj,ci,cj]

namespace Graph

variable {V : Type} [Fintype V] (G : Graph V)

def deg (i : V) := ∑ j, G.w i j

def total := (∑ i, G.deg i)/2

def score (f : V → V → ℝ) := (∑ i, ∑ j, G.w i j * f i j)/2

def cut (c : V → Bool) := G.score (sep c)

def CutGap (M g : ℝ) := ∀ c, G.cut c = M ∨ G.cut c ≤ M - g

def Free (M : ℝ) (c : V → Bool) (S : Finset V) :=
  ∀ d : V → Bool, (∀ i ∉ S, d i = c i) → G.cut d = M

def FreeBound (M F : ℝ) :=
  ∀ (c : V → Bool) (S : Finset V), G.Free M c S → (∑ i ∈ S, G.deg i) ≤ F

def same (c : V → Bool) (i j : V) := if c i = c j then G.w i j else 0

def uncutDeg (c : V → Bool) (i : V) := ∑ j, G.same c i j

def delta (c : V → Bool) (i : V) := G.deg i - 2*G.uncutDeg c i

def signed (c : V → Bool) (i j : V) := if c i = c j then G.w i j else -G.w i j

def tied (c : V → Bool) := univ.filter fun i => G.delta c i = 0

def loss (M : ℝ) (c : V → Bool) : Quad V where
  c := M-G.cut c
  l := G.delta c
  K := G.signed c
  sym := by
    intro i j
    simp only [signed,eq_comm (a:=c i) (b:=c j),G.sym i j]
  diag := by intro i; simp [signed,G.diag]

theorem deg_nn (i : V) : 0 ≤ G.deg i := sum_nonneg fun j _ => G.nn i j

theorem wt_deg (i j : V) : G.w i j ≤ G.deg i :=
  single_le_sum (fun k _ => G.nn i k) (mem_univ j)

theorem uncut_nn (c : V → Bool) (i : V) : 0 ≤ G.uncutDeg c i := by
  refine sum_nonneg fun j _ => ?_
  unfold same; split
  · exact G.nn _ _
  · exact le_rfl

theorem score_le {f k : V → V → ℝ} (h : ∀ i j, f i j ≤ k i j) :
    G.score f ≤ G.score k := by
  unfold score
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _ _) (G.nn _ _)

theorem score_add (f k : V → V → ℝ) :
    G.score (fun i j => f i j+k i j) = G.score f + G.score k := by
  simp only [score,mul_add,sum_add_distrib,add_div]

theorem score_sub (f k : V → V → ℝ) :
    G.score (fun i j => f i j-k i j) = G.score f - G.score k := by
  simp only [score,mul_sub,sum_sub_distrib,sub_div]

theorem score_mul (s : ℝ) (f : V → V → ℝ) :
    G.score (fun i j => s*f i j) = s*G.score f := by
  have e (i j : V) : G.w i j * (s*f i j) = s*(G.w i j*f i j) := by ring
  simp only [score,e,← mul_sum]
  ring

theorem score_const (s : ℝ) : G.score (fun _ _ => s) = G.total * s := by
  simp only [score,← sum_mul,total,deg]
  ring

theorem score_both (u : V → ℝ) :
    G.score (fun i j => u i+u j) = dot G.deg u := by
  have e : (∑ i, ∑ j, G.w i j*u j) = ∑ i, G.deg i*u i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [G.sym _ i]
    rw [← sum_mul]
    rfl
  unfold score
  simp only [mul_add,sum_add_distrib,e]
  simp only [← sum_mul,deg,dot]
  ring

theorem cut_le (c : V → Bool) : G.cut c ≤ G.total := by
  have h (i j : V) : sep c i j ≤ 1 := by unfold sep; split <;> norm_num
  exact (G.score_le h).trans_eq ((G.score_const 1).trans (mul_one _))

theorem uncut_total (c : V → Bool) :
    (∑ i, G.uncutDeg c i) = 2*(G.total-G.cut c) := by
  have e (i j : V) : G.same c i j = G.w i j - G.w i j*sep c i j := by
    unfold same sep; split <;> ring
  simp only [uncutDeg,e,sum_sub_distrib,total,deg,cut,score]
  ring

theorem signed_sum (c : V → Bool) (i : V) :
    ∑ j, G.signed c i j = -G.delta c i := by
  have e (j : V) : G.signed c i j = 2*G.same c i j - G.w i j := by
    unfold same signed; split <;> ring
  simp only [e,sum_sub_distrib,← mul_sum,delta,deg,uncutDeg]
  ring

theorem loss_eq (M : ℝ) (c : V → Bool) (x : V → ℝ) :
    (G.loss M c).val x = M - G.score (switchProb c x) := by
  have e (i j : V) : G.w i j * switchProb c x i j =
      G.w i j * sep c i j + (G.signed c i j*x i+G.signed c i j*x j) -
      2*(G.signed c i j*x i*x j) := by
    unfold switchProb cross signed sep
    split <;> ring
  have h₁ : (∑ i, ∑ j, G.signed c i j*x i) = -dot (G.delta c) x := by
    simp only [dot,← sum_mul,G.signed_sum,neg_mul,sum_neg_distrib]
  have h₂ : (∑ i, ∑ j, G.signed c i j*x j) = -dot (G.delta c) x := by
    rw [sum_comm]
    refine Eq.trans ?_ h₁
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (fun u => u*x i) ((G.loss M c).sym j i)
  change M-G.cut c + dot (G.delta c) x + bil (G.signed c) x x = _
  rw [bil_expand]
  unfold cut score
  simp only [e,sum_add_distrib,sum_sub_distrib,h₁,h₂,← mul_sum]
  ring

variable {G} {M g : ℝ}

theorem CutGap.loss_gap (h : G.CutGap M g) (c : V → Bool) : (G.loss M c).Gap g := by
  intro x hx
  rw [G.loss_eq,switch_corner c hx]
  rcases h (flip c x) with he|he
  · exact .inl (sub_eq_zero.mpr he.symm)
  · exact .inr (le_sub_comm.mpr he)

theorem CutGap.modal [DecidableEq V] (h : G.CutGap M g) (hg : 0 < g)
    {c : V → Bool} {x : V → ℝ} (hx : HalfCube x) (hf : (G.loss M c).val x < g/4) :
    G.cut c = M := (sub_eq_zero.mp ((h.loss_gap c).modal hg hx hf)).symm

#print axioms uncut_total
#print axioms loss_eq
#print axioms CutGap.modal
end Graph
end Dominant
