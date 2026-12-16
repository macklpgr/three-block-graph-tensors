import DomLoss

/-! # Weighted independent-set rounding on the tied subgraph -/
open Finset
noncomputable section
namespace Dominant.Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (c : V → Bool)

def penalty (i j : V) := if G.conflict c i j then min (G.deg i) (G.deg j) else 0

theorem penalty_sym (i j : V) : G.penalty c i j = G.penalty c j i := by
  simp only [penalty,conflict,G.sym i j,min_comm,and_left_comm]

theorem penalty_diag (i : V) : G.penalty c i i = 0 := by
  simp [penalty,conflict,G.diag]

theorem penalty_nn (i j : V) : 0 ≤ G.penalty c i j := by
  unfold penalty
  split
  · exact le_min (G.deg_nn _) (G.deg_nn _)
  · exact le_rfl

theorem penalty_max (i j : V) : G.penalty c i j ≤ 4*(G.total-G.cut c) := by
  unfold penalty
  split
  · exact (min_le_left _ _).trans (tied_max (show G.conflict c i j from ‹_›).1)
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (G.cut_le c))

theorem penalty_sq :
    (∑ i, ∑ j, (G.penalty c i j)^2) ≤ 16*(G.total-G.cut c)^2 := by
  let d := masked G.deg (G.tied c)
  have hp (i j : V) : G.penalty c i j ≤ d i := by
    unfold penalty
    split
    · rw [show d i = G.deg i from if_pos (show G.conflict c i j from ‹_›).1]
      exact min_le_left _ _
    · unfold d masked; split
      · exact G.deg_nn i
      · exact le_rfl
  have hu (i j : V) : (G.penalty c i j)^2 ≤ d i*d j := by
    rw [sq]
    exact mul_le_mul (hp i j) ((G.penalty_sym c i j).trans_le (hp j i))
      (G.penalty_nn c i j) ((G.penalty_nn c i j).trans (hp i j))
  have hs : (∑ i, ∑ j, (G.penalty c i j)^2) ≤ ∑ i, ∑ j, d i*d j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j
  simp only [← mul_sum,← sum_mul,d,sum_masked] at hs
  refine hs.trans ?_
  have he := pow_le_pow_left₀ (sum_nonneg fun i (_ : i ∈ G.tied c) => G.deg_nn i)
    (G.tied_total c) 2
  linarith only [he]

def reserve (F : ℝ) : Quad V where
  c := F
  l := fun i => -G.deg i
  K := fun i j => G.penalty c i j / 2
  sym := fun i j => by rw [G.penalty_sym c i j]
  diag := fun i => by rw [G.penalty_diag]; norm_num

theorem reserve_eq (F : ℝ) (x : V → ℝ) :
    (G.reserve c F).val x = F - dot G.deg x + bil (G.penalty c) x x / 2 := by
  have e (i j : V) : G.penalty c i j / 2 * x i*x j = G.penalty c i j*x i*x j / 2 := by ring
  simp only [Quad.val,reserve,dot,neg_mul,sum_neg_distrib,bil_expand,e,← sum_div]
  ring

variable {G c} {M g F U : ℝ} {i j : V} {S : Finset V}

theorem penalty_ge (hi : i ∈ G.tied c) (hj : j ∈ G.tied c) :
    G.w i j ≤ G.penalty c i j := by
  rcases (G.nn i j).eq_or_lt with e|e
  · exact e.symm.trans_le (G.penalty_nn c i j)
  · rw [penalty,if_pos (show G.conflict c i j from ⟨hi,hj,e⟩)]
    exact le_min (G.wt_deg i j) ((G.sym i j).trans_le (G.wt_deg j i))

theorem reserve_erase (hi : i ∈ S) (hj : j ∈ S) (he : G.conflict c i j)
    (hd : G.deg i ≤ G.deg j) :
    (G.reserve c F).val (ind (S.erase i)) ≤ (G.reserve c F).val (ind S) := by
  have hy : put (ind S) i 0 = ind (S.erase i) := by
    ext k
    by_cases hki : k=i <;> simp [ind,masked,put,hki]
  have hq : G.deg i / 2 ≤ dot ((G.reserve c F).K i) (ind S) := by
    rw [dot_ind]
    have hk (k : V) (_ : k ∈ S) : 0 ≤ (G.reserve c F).K i k :=
      div_nonneg (G.penalty_nn c i k) (by norm_num)
    refine le_trans ?_ (single_le_sum hk hj)
    simp [reserve,penalty,he,min_eq_left hd]
  have he' : ind S i = 1 := if_pos hi
  rw [← hy,Quad.update,he',Quad.partialAt]
  change _ + (0-1)*(-G.deg i + 2*_) ≤ _
  linarith only [hq]

theorem Opt.reserve_ind (h : G.Opt M g c) (hF : G.FreeBound M F) (hs : S ⊆ G.tied c) :
    0 ≤ (G.reserve c F).val (ind S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hind : G.Ind S
    · rw [reserve_eq,dot_ind]
      have hi (k : V) : 0 ≤ ind S k := by unfold ind masked; split <;> norm_num
      have hb : 0 ≤ bil (G.penalty c) (ind S) (ind S) := by
        rw [bil_expand]
        exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (G.penalty_nn c i j) (hi i)) (hi j)
      exact add_nonneg (sub_nonneg.mpr (hF _ _ (h.free hs hind)))
        (div_nonneg hb (by norm_num))
    unfold Ind at hind
    push_neg at hind
    obtain ⟨i,hi,j,hj,hw⟩ := hind
    have hp := lt_of_le_of_ne (G.nn i j) (Ne.symm hw)
    rcases le_total (G.deg i) (G.deg j) with hd|hd
    · exact (ih _ (erase_ssubset hi) ((erase_subset _ _).trans hs)).trans
        (reserve_erase hi hj ⟨hs hi,hs hj,hp⟩ hd)
    · rw [G.sym] at hp
      exact (ih _ (erase_ssubset hj) ((erase_subset _ _).trans hs)).trans
        (reserve_erase hj hi ⟨hs hj,hs hi,hp⟩ hd)

theorem Opt.reserve_bound (h : G.Opt M g c) (hF : G.FreeBound M F)
    {x : V → ℝ} (hx : Cube x) (hs : ∀ i ∉ G.tied c, x i = 0) :
    0 ≤ (G.reserve c F).val x := by
  obtain ⟨y,hy,hout,hle⟩ := (G.reserve c F).round x (G.tied c) (b:=1) (fun i _ => hx i)
  let S := (G.tied c).filter (fun i => y i = 1)
  have he : y = ind S := by
    ext i
    by_cases hi : i ∈ G.tied c
    · rcases hy i hi with e|e <;> simp [ind,masked,S,hi,e]
    · simp [ind,masked,S,hi,hout i hi,hs i hi]
  rw [he] at hle
  exact (h.reserve_ind hF (filter_subset _ _)).trans hle

theorem Opt.independent_bound (h : G.Opt M g c) (hF : G.FreeBound M F)
    {v : V → ℝ} (hU : 0 < U) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ U) :
    dot G.deg (masked v (G.tied c)) ≤ F*U + 1/(2*U) * bil (G.penalty c) v v := by
  let y := masked v (G.tied c)
  have hx : Cube (fun i => U⁻¹*y i) := by
    intro i
    simp only [y,masked]
    split
    · exact ⟨mul_nonneg (inv_nonneg.mpr hU.le) (hv i).1,
        (inv_mul_le_iff₀ hU).mpr (by rw [mul_one]; exact (hv i).2)⟩
    · simp
  have he : bil (G.penalty c) y y = bil (G.penalty c) v v := by
    rw [bil_expand,bil_expand]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ G.tied c <;> by_cases hj : j ∈ G.tied c <;>
      simp [y,masked,penalty,conflict,hi,hj]
  have hh := h.reserve_bound hF hx (fun i hi => by simp [y,masked,hi])
  rw [reserve_eq,dot_scale,bil_scale,he] at hh
  change dot G.deg y ≤ _
  field_simp at hh ⊢
  linarith only [hh]

#print axioms penalty_sq
#print axioms Opt.independent_bound
end Dominant.Graph
