import ParMajor

/-! # Estimates from one majority column -/
open Finset
noncomputable section
namespace SignedEnergy

structure Column (S T K L D R X : ℝ) : Prop where
  split : S = D+T
  loss : 2*S = K+X
  tn : 0 ≤ T
  budget : 2*T ≤ K
  dn : 0 ≤ D
  xn : 0 ≤ X
  short : R ≤ 2*D
  deep : D-d/2*K ≤ L

namespace Column
variable {S T K L D R X : ℝ}

theorem kn (h : Column S T K L D R X) : 0 ≤ K := by linarith only [h.tn,h.budget]
end Column

namespace Pattern
variable {V : Type} (P : Pattern V) {i j : V}

def S (R : Finset V) (i : V) := ∑ j ∈ R, P.M i j

def T (R : Finset V) (i : V) := ∑ j ∈ R, P.G i j

def K₀ (R : Finset V) (i : V) := ∑ j ∈ R, P.K i j

def L (R : Finset V) (i : V) := ∑ j ∈ R, P.M i j*P.G i j

def R₀ (R : Finset V) (i : V) := ∑ j ∈ R, (P.G i j)^2

def X (R : Finset V) (i : V) := ∑ j ∈ R, (P.M i j)^2

theorem signed_id (i j : V) : 2*P.G i j + P.signed (fun c => B c^2) i j = P.K i j := by
  unfold G K signed
  split <;> simp only [id_eq] <;> linarith only [B_id (P.nn i j)]

variable [DecidableEq V]

def D (R : Finset V) (i : V) := ∑ j ∈ R, P.H i j

theorem short_edge (he : i ≠ j) :
    (P.G i j)^2 + P.signed (fun c => B c^2) i j ≤ 2*P.H i j := by
  by_cases h : P.s i=P.s j
  · rw [H,if_pos ⟨he,h⟩]
    simp only [G,signed,h,if_true]
    linarith only [B_delta (P.nn i j) (P.le i j)]
  · simp [G,signed,H,h]

theorem deep_edge (he : i ≠ j) :
    P.H i j + P.signed (fun c => d/2*c-B c^2) i j ≤
      P.M i j*P.G i j + d/2*P.K i j := by
  by_cases h : P.s i=P.s j
  · rw [H,if_pos ⟨he,h⟩]
    simp only [M_eq,G,K,signed,h,id_eq,if_true]
    linarith only [critical (P.nn i j) (P.le i j)]
  · simp [M_eq,G,K,signed,H,h]
    linarith

theorem column {R : Finset V} (hi : i ∉ R) (hm : P.Major R i) :
    Column (P.S R i) (P.T R i) (P.K₀ R i) (P.L R i) (P.D R i) (P.R₀ R i) (P.X R i) := by
  have hh (j : V) (hj : j ∈ R) : i ≠ j := fun e => hi (e.symm ▸ hj)
  have hb := hm _ good_B2
  constructor
  · unfold S D T
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => (P.off (hh j hj)).trans (add_comm _ _)
  · unfold S K₀ X
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by linarith only [P.M_sq i j]
  · exact hm _ good_B
  · unfold T K₀
    rw [mul_sum]
    have he := sum_congr (s₁:=R) rfl (fun j _ => P.signed_id i j)
    rw [sum_add_distrib] at he
    linarith only [he,hb]
  · exact sum_nonneg fun j _ => P.H_nn i j
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · have he := sum_le_sum fun j hj => P.short_edge (hh j hj)
    rw [sum_add_distrib,← mul_sum] at he
    unfold R₀ D
    linarith only [he,hb]
  · have he := sum_le_sum fun j hj => P.deep_edge (hh j hj)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum] at he
    unfold D K₀ L
    linarith only [he,hm _ good_defect]

#print axioms column
end Pattern
end SignedEnergy
