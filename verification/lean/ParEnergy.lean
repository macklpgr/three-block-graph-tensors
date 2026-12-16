import ParOdd

/-! # The sharp upper estimate for an arbitrary probability -/
open Finset
noncomputable section
namespace SignedEnergy

def capacity (h : ℕ) : ℝ := 2*(h/2:ℕ)/d + (h%2:ℕ)

def scale (h : ℕ) : ℝ := d*capacity h

theorem scale_eq (h : ℕ) : scale h + (h%2:ℕ)*a = h := by
  have he : (2:ℝ)*(h/2:ℕ) + (h%2:ℕ) = h := by exact_mod_cast (show 2*(h/2)+h%2=h by omega)
  rw [scale,capacity,mul_add,mul_div_cancel₀ _ d_pos.ne']
  linarith only [he,congrArg (fun x : ℝ => x*(h%2:ℕ)) ad]

theorem scale_pos {h : ℕ} (hh : 0 < h) : 0 < scale h := by
  have he : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : ((h%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show h%2≤1 by omega)
  linarith only [scale_eq h,he,mul_le_mul_of_nonneg_right h₁ a_nn,a_lt]

theorem cap_pos {h : ℕ} (hh : 0 < h) : 0 < capacity h :=
  pos_of_mul_pos_right (scale_pos hh) d_pos.le

variable {V : Type}

structure Prob (S : Finset V) (w : V → ℝ) : Prop where
  nn : ∀ i ∈ S, 0 ≤ w i
  sum : ∑ i ∈ S, w i = 1

theorem Prob.nonempty {S : Finset V} {w : V → ℝ} (h : Prob S w) : 0 < S.card := by
  by_contra! he
  have hh := h.sum
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),sum_empty] at hh
  exact zero_ne_one hh

def normed (S : Finset V) (w : V → ℝ) (i : V) := scale S.card * w i

theorem Prob.normed {S : Finset V} {w : V → ℝ} (h : Prob S w) (i : V) (hi : i ∈ S) :
    0 ≤ normed S w i := mul_nonneg (scale_pos h.nonempty).le (h.nn i hi)

namespace Pattern
variable (P : Pattern V) {S : Finset V} {w : V → ℝ}

def energy (S : Finset V) (w : V → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, w i*w j*Real.sqrt (1-P.K i j)

theorem energy_eq (hw : Prob S w) : Q S P.M w = 1-P.energy S w := by
  have he (i j : V) : P.M i j*w i*w j = w i*w j-w i*w j*Real.sqrt (1-P.K i j) := by
    unfold M
    ring
  simp only [Q,he,sum_sub_distrib,energy,← mul_sum,hw.sum,mul_one]

variable [DecidableEq V]

theorem identity (hw : Prob S w) :
    P.phi S (normed S w) - (S.card%2:ℕ)*a*d =
      (scale S.card)^2*(1-1/capacity S.card-P.energy S w) := by
  have hc := cap_pos hw.nonempty
  have he : scale S.card * (1/capacity S.card) = d := by
    rw [scale]
    field_simp
  rw [P.phi_eq]
  unfold normed
  rw [Q.scale,← mul_sum,hw.sum,P.energy_eq hw]
  linarith only [congrArg (fun z => d*z) (scale_eq S.card),
    congrArg (fun z => scale S.card*z) he]

theorem upper (hw : Prob S w) : P.energy S w ≤ 1-1/capacity S.card := by
  have he := sub_nonneg.mpr (P.parity S hw.normed)
  rw [P.identity hw] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (sq_pos_of_pos (scale_pos hw.nonempty)))

theorem tight (hw : Prob S w) : P.energy S w = 1-1/capacity S.card ↔
    P.phi S (normed S w) = (S.card%2:ℕ)*a*d := by
  rw [← sub_eq_zero (a:=P.phi S (normed S w)), P.identity hw,mul_eq_zero]
  exact ⟨fun e => .inr (sub_eq_zero.mpr e.symm),fun e =>
    (sub_eq_zero.mp (e.resolve_left (sq_pos_of_pos (scale_pos hw.nonempty)).ne')).symm⟩

end Pattern

theorem energy_bound [Fintype V] (c : V → V → ℝ) (s : V → Bool) (w : V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (hu : ∀ i j, c i j ≤ 1) (hs : ∀ i j, c i j = c j i)
    (hd : ∀ i, c i i = 1) (hm : ∀ i j k, min (c i k) (c j k) ≤ c i j)
    (hw : ∀ i, 0 ≤ w i) (he : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*Real.sqrt (1-(if s i=s j then c i j else -c i j))) ≤
      1-1/capacity (Fintype.card V) := by
  classical
  let P : Pattern V := ⟨c,s,hn,hu,hs,hd,hm⟩
  exact P.upper (S:=univ) (w:=w) ⟨fun i _ => hw i,he⟩

#print axioms Pattern.tight
#print axioms energy_bound
end SignedEnergy
