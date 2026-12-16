import ParQuad

/-! # Decomposition into a signed positive kernel and a nonnegative error -/
open Finset
noncomputable section
namespace SignedEnergy

structure Pattern (V : Type) where
  c : V → V → ℝ
  s : V → Bool
  nn : ∀ i j, 0 ≤ c i j
  le : ∀ i j, c i j ≤ 1
  sym : Sym c
  diag : ∀ i, c i i = 1
  ultra : Ultra c

namespace Pattern
variable {V : Type} (P : Pattern V)

def signed (F : ℝ → ℝ) (i j : V) :=
  if P.s i = P.s j then F (P.c i j) else -F (P.c i j)

def K := P.signed id

def G := P.signed B

def M (i j : V) := 1-Real.sqrt (1-P.K i j)

def eps (i : V) : ℝ := if P.s i then 1 else -1

theorem signed_sym (F : ℝ → ℝ) : Sym (P.signed F) := by
  intro i j
  simp [signed,P.sym i j,eq_comm (a:=P.s i) (b:=P.s j)]

theorem M_sym : Sym P.M := by
  intro i j
  rw [M,M,K,P.signed_sym _ i j]

theorem G_sym : Sym P.G := P.signed_sym _

theorem M_diag (i : V) : P.M i i = 1 := by simp [M,K,signed,P.diag]

theorem G_diag (i : V) : P.G i i = a := by norm_num [G,signed,B,P.diag,a]

theorem signed_eq (F : ℝ → ℝ) (i j : V) :
    P.signed F i j = F (P.c i j)*P.eps i*P.eps j := by
  cases hi : P.s i <;> cases hj : P.s j <;> simp [signed,eps,hi,hj]

theorem M_eq (i j : V) : P.M i j =
    if P.s i = P.s j then A (P.c i j) else -B (P.c i j) := by
  by_cases h : P.s i = P.s j
  · simp [M,A,K,signed,h]
  · simp [M,B,K,signed,h]

theorem M_sq (i j : V) : 2*P.M i j-(P.M i j)^2 = P.K i j := by
  rw [P.M_eq,K,signed]
  split
  · exact A_id (P.le _ _)
  · simp only [id_eq]
    linarith only [B_id (P.nn i j)]

theorem G_zero {i j : V} (he : P.c i j = 0) : P.G i j = 0 := by
  simp [G,signed,B,he]

theorem G_psd (S : Finset V) (w : V → ℝ) : 0 ≤ Q S P.G w := by
  classical
  let f (i j : V) := B (P.c i j)
  have hs : Sym f := fun i j => congrArg B (P.sym i j)
  have hu : Ultra f := by
    intro i j k
    apply le_trans _ (B_mono (P.ultra i j k))
    unfold f
    rcases le_total (P.c i k) (P.c j k) with h|h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact min_le_right _ _
  have he : Q S P.G w = Q S f (fun i => P.eps i*w i) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [G,P.signed_eq]
    unfold f
    ring
  rw [he]
  exact (zero_mul _).symm.trans_le (psd_bound hs hu _ (fun i _ j _ => B_nn (P.nn i j)))

variable [DecidableEq V]

def H (i j : V) :=
  if i ≠ j ∧ P.s i = P.s j then delta (P.c i j) else 0

def phi (S : Finset V) (w : V → ℝ) :=
  d*(∑ i ∈ S, (w i-1)^2) + Q S P.G w + Q S P.H w

theorem H_sym : Sym P.H := by
  intro i j
  simp [H,ne_comm (a:=i) (b:=j),eq_comm (a:=P.s i) (b:=P.s j),P.sym i j]

theorem H_diag (i : V) : P.H i i = 0 := by simp [H]

theorem H_nn (i j : V) : 0 ≤ P.H i j := by
  unfold H
  split
  · exact delta_nn (P.nn _ _) (P.le _ _)
  · exact le_rfl

theorem H_Q {S : Finset V} {w : V → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) : 0 ≤ Q S P.H w :=
  Q.nonneg (fun i _ j _ => P.H_nn i j) hw

theorem off {i j : V} (h : i ≠ j) : P.M i j = P.G i j + P.H i j := by
  by_cases he : P.s i = P.s j <;> simp [M_eq,G,signed,H,h,he,delta]

theorem decomp (i j : V) :
    P.M i j = (if i=j then d else 0) + P.G i j + P.H i j := by
  by_cases he : i=j
  · subst j; rw [P.M_diag,P.G_diag,P.H_diag,if_pos rfl]; linarith only [ad]
  · rw [if_neg he,zero_add,P.off he]

theorem phi_eq (S : Finset V) (w : V → ℝ) :
    P.phi S w = Q S P.M w - 2*d*(∑ i ∈ S, w i) + S.card*d := by
  have he (i : V) (hi : i ∈ S) :
      (∑ j ∈ S, P.M i j*w i*w j) =
      d*(w i-1)^2 + (∑ j ∈ S, P.G i j*w i*w j) +
      (∑ j ∈ S, P.H i j*w i*w j) + 2*d*w i - d := by
    simp only [P.decomp,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,if_pos hi]
    ring
  unfold phi Q
  rw [sum_congr rfl he]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

#print axioms G_psd
#print axioms phi_eq
end Pattern
end SignedEnergy
