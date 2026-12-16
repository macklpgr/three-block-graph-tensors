import ParError

/-! # The parity correction and its equality conditions -/
open Finset
noncomputable section
namespace SignedEnergy.Pattern

variable {V : Type} [DecidableEq V] (P : Pattern V) {R S : Finset V} {i : V} {w : V → ℝ}

theorem lower_bound (hi : i ∉ R) (hw : ∀ j ∈ R, 0 ≤ w j) (q : ℝ) :
    lower (P.S R i) (P.T R i) (P.L R i) (P.R₀ R i) (P.X R i) (w i) q ≤
      d*(P.phi (insert i R) w-a*d) := by
  rw [P.certificate hi w q]
  linarith only [P.squares_nn R i w q,mul_nonneg d_pos.le (P.gain_nn hi w q),
    mul_nonneg d_pos.le (P.H_Q hw)]

theorem head_le (hi : i ∉ R) (hm : P.Major R i) (hw : ∀ j ∈ insert i R, 0 ≤ w j)
    (he : P.phi (insert i R) w ≤ a*d) : w i ≤ d := by
  by_contra! hx
  have hp := (P.positive hw he (mem_insert_self i R)).2
  have hq : P.D R i = d*(P.D R i/d) := (mul_div_cancel₀ _ d_pos.ne').symm
  have hl := (P.column hi hm).lower_strict hq (P.short hi hw he) hx hp.le
  have hu := P.lower_bound hi (fun j hj => hw j (mem_insert_of_mem hj)) (P.D R i/d)
  exact (hl.trans_le hu).not_ge (mul_nonpos_of_nonneg_of_nonpos d_pos.le (sub_nonpos.mpr he))

theorem tight_square (hi : i ∉ R) (hm : P.Major R i) (hw : ∀ j ∈ insert i R, 0 ≤ w j)
    (he : P.phi (insert i R) w ≤ a*d) :
    P.phi (insert i R) w = a*d ∧ w i = d ∧ P.squares R i w 0 = 0 ∧
    Q R P.G w = 0 ∧ Q R P.H w = 0 := by
  have hx := P.head_le hi hm hw he
  have hl := (P.column hi hm).lower_small (hw i (mem_insert_self _ _)) hx
  have hh := P.certificate hi w 0
  have ht := mul_nonpos_of_nonneg_of_nonpos d_pos.le (sub_nonpos.mpr he)
  have h₁ := mul_nonneg d_pos.le (sq_nonneg (w i-d))
  have h₂ := P.squares_nn R i w 0
  have h₃ := mul_nonneg d_pos.le (P.G_psd R w)
  have h₄ := mul_nonneg d_pos.le (P.H_Q (fun j hj => hw j (mem_insert_of_mem hj)))
  simp only [gain,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at hh
  have hh' (y : ℝ) (hy : d*y=0) : y=0 := (mul_eq_zero.mp hy).resolve_left d_pos.ne'
  refine ⟨sub_eq_zero.mp (hh' _ ?_),sub_eq_zero.mp (sq_eq_zero_iff.mp (hh' _ ?_)),
    ?_,hh' _ ?_,hh' _ ?_⟩ <;> linarith only [hl,hh,ht,h₁,h₂,h₃,h₄]

theorem odd_rigid (hi : i ∉ R) (hm : P.Major R i) (hw : ∀ j ∈ insert i R, 0 ≤ w j)
    (he : P.phi (insert i R) w ≤ a*d) :
    P.phi (insert i R) w = a*d ∧ w i = d ∧ (∀ j ∈ R, w j = 1-P.M i j) ∧
    Q R P.G w = 0 ∧ Q R P.H w = 0 := by
  obtain ⟨hv,hx,hs,hg,hh⟩ := P.tight_square hi hm hw he
  refine ⟨hv,hx,fun j hj => ?_,hg,hh⟩
  have hl : (d*(w j-1)+w i*(P.M i j-0*P.G i j))^2 ≤ P.squares R i w 0 :=
    single_le_sum (fun k _ => sq_nonneg (d*(w k-1)+w i*(P.M i k-0*P.G i k))) hj
  rw [hs,hx] at hl
  have ht := sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _))
  apply mul_left_cancel₀ d_pos.ne'
  linarith only [ht]

theorem odd (ho : S.card % 2 = 1) (hw : ∀ j ∈ S, 0 ≤ w j) : a*d ≤ P.phi S w := by
  obtain ⟨i,hi,hm⟩ := P.major S ho
  rcases le_total (a*d) (P.phi S w) with he|he
  · exact he
  have h' := P.odd_rigid (notMem_erase i S) hm (w:=w) (by rwa [insert_erase hi])
    (by rwa [insert_erase hi])
  rw [insert_erase hi] at h'
  exact h'.1.ge

theorem zero_rigid (hw : ∀ j ∈ S, 0 ≤ w j) (he : P.phi S w = 0) :
    (∀ i ∈ S, w i = 1) ∧ Q S P.G w = 0 ∧ Q S P.H w = 0 := by
  have hh := P.H_Q hw
  have hg := P.G_psd S w
  have hn := mul_nonneg d_pos.le (err_nn S w)
  change d*err S w + Q S P.G w + Q S P.H w = 0 at he
  have hu : d*err S w = 0 := by linarith only [he,hg,hh,hn]
  have hz := (mul_eq_zero.mp hu).resolve_left d_pos.ne'
  refine ⟨fun i hi => ?_,by linarith only [he,hg,hh,hn],by linarith only [he,hg,hh,hn]⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm ((single_err hi w).trans_eq hz) (sq_nonneg _)))

theorem parity (S : Finset V) (hw : ∀ j ∈ S, 0 ≤ w j) :
    (S.card%2:ℕ)*a*d ≤ P.phi S w := by
  by_cases ho : S.card % 2 = 1
  · rw [ho,Nat.cast_one,one_mul]
    exact P.odd ho hw
  · rw [show S.card%2=0 by omega,Nat.cast_zero,zero_mul,zero_mul]
    exact P.phi_nn S hw

#print axioms odd_rigid
#print axioms parity
end SignedEnergy.Pattern
