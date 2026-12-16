import ParEnergy

/-! # A positive zero vector of both error terms forces opposite pairs -/
open Finset
noncomputable section
namespace SignedEnergy.Pattern

variable {V : Type} {P : Pattern V} {S : Finset V} {i j k : V} {w : V → ℝ}

def Paired (P : Pattern V) (S : Finset V) :=
  ∀ i ∈ S, ∃ j ∈ S, i ≠ j ∧ P.s i ≠ P.s j ∧ P.c i j = 1 ∧
    ∀ k ∈ S, k ≠ i → k ≠ j → P.c i k = 0

variable [DecidableEq V]

structure Null (P : Pattern V) (S : Finset V) (w : V → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < w i
  g : Q S P.G w = 0
  h : Q S P.H w = 0

namespace Null

theorem foe (n : P.Null S w) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hc : 0 < P.c i j) : P.s i ≠ P.s j := by
  intro he
  have hh : 0 < P.H i j := by
    rw [H,if_pos ⟨hne,he⟩]
    exact (sq_pos_of_pos (B_pos hc)).trans_le (B_delta hc.le (P.le i j))
  have hp (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) :
      0 ≤ P.H u v*w u*w v :=
    mul_nonneg (mul_nonneg (P.H_nn _ _) (n.pos _ hu).le) (n.pos _ hv).le
  have hl := (single_le_sum (hp i hi) hj).trans
    (single_le_sum (fun u hu => sum_nonneg (hp u hu)) hi)
  exact (mul_pos (mul_pos hh (n.pos _ hi)) (n.pos _ hj)).not_ge (hl.trans_eq n.h)

theorem isolated (n : P.Null S w) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (hc : 0 < P.c i j) (hk : k ∈ S) (hki : k ≠ i) (hkj : k ≠ j) :
    P.c i k = 0 := by
  rcases (P.nn i k).eq_or_lt with h|h
  · exact h.symm
  have e₁ := n.foe hi hj hne hc
  have e₂ := n.foe hi hk hki.symm h
  have hp : 0 < P.c j k := (lt_min hc h).trans_le (by
    rw [P.sym i j,P.sym i k]
    exact P.ultra _ _ _)
  have e₃ := n.foe hj hk hkj.symm hp
  cases h₁ : P.s i <;> cases h₂ : P.s j <;> cases h₃ : P.s k <;>
    simp [h₁,h₂,h₃] at e₁ e₂ e₃

theorem neighbor (n : P.Null S w) (hi : i ∈ S) :
    ∃ j ∈ S, i ≠ j ∧ 0 < P.c i j := by
  by_contra! hn
  have hs : (∑ j ∈ S.erase i, P.G i j*w j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    rw [P.G_zero (le_antisymm (hn j hj hji.symm) (P.nn i j)),zero_mul]
  have he := Q.insert P.G_sym w (notMem_erase i S)
  rw [insert_erase hi,n.g,P.G_diag,hs] at he
  linarith only [he,P.G_psd (S.erase i) w,mul_pos a_pos (sq_pos_of_pos (n.pos i hi))]

theorem full_pair (n : P.Null S w) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (hc : 0 < P.c i j) : P.c i j = 1 ∧ w i = w j := by
  let R := (S.erase i).erase j
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have he (k : V) (hk : k ∈ R) : k ∈ S ∧ k ≠ i ∧ k ≠ j := by
    obtain ⟨e,hk⟩ := mem_erase.mp hk
    obtain ⟨e',hk⟩ := mem_erase.mp hk
    exact ⟨hk,e',e⟩
  have h₁ : (∑ k ∈ R, P.G i k*w k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hk,hki,hkj⟩ := he k hk
    rw [P.G_zero (n.isolated hi hj hne hc hk hki hkj),zero_mul]
  have h₂ : (∑ k ∈ R, P.G j k*w k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hk,hki,hkj⟩ := he k hk
    rw [P.G_zero (n.isolated hj hi hne.symm (hc.trans_eq (P.sym i j)) hk hkj hki),zero_mul]
  have hnj : j ∉ R := notMem_erase _ _
  have hni : i ∉ insert j R := by simp [R,hne]
  have hs : insert i (insert j R) = S := by rw [show insert j R = S.erase i
    from insert_erase hj',insert_erase hi]
  have hg := Q.insert P.G_sym w hni
  have hx : P.G i j = -B (P.c i j) := if_neg (n.foe hi hj hne hc)
  rw [hs,n.g,Q.insert P.G_sym w hnj,P.G_diag,P.G_diag,h₂,sum_insert hnj,h₁,hx] at hg
  have hp := P.G_psd R w
  have hw := mul_pos (n.pos i hi) (n.pos j hj)
  have hb := B_bound (P.le i j)
  have hm := mul_nonneg (sub_nonneg.mpr hb) hw.le
  have hd := mul_nonneg a_nn (sq_nonneg (w i-w j))
  have ht : (a-B (P.c i j))*(w i*w j) = 0 := by linarith only [hg,hp,hm,hd]
  have hu : a*(w i-w j)^2 = 0 := by linarith only [hg,hp,hm,hd]
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hw.ne')
  have hb' : B 1 = a := by norm_num [B,a]
  exact ⟨B_inj hc.le zero_le_one (ha.symm.trans hb'.symm),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left a_pos.ne'))⟩

theorem mates (n : P.Null S w) (hi : i ∈ S) :
    ∃ j ∈ S, i ≠ j ∧ P.s i ≠ P.s j ∧ P.c i j = 1 ∧ w i = w j ∧
      ∀ k ∈ S, k ≠ i → k ≠ j → P.c i k = 0 := by
  obtain ⟨j,hj,hne,hc⟩ := n.neighbor hi
  obtain ⟨he,hw⟩ := n.full_pair hi hj hne hc
  exact ⟨j,hj,hne,n.foe hi hj hne hc,he,hw,fun _ hk => n.isolated hi hj hne hc hk⟩

theorem paired (n : P.Null S w) : P.Paired S := by
  intro i hi
  obtain ⟨j,hj,hne,hs,hc,_,ho⟩ := n.mates hi
  exact ⟨j,hj,hne,hs,hc,ho⟩

#print axioms full_pair
#print axioms paired
end Null
end SignedEnergy.Pattern
