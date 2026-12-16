import DomTriangle

/-! # The free-set construction, including the all-label mass tests -/
open Finset
noncomputable section
namespace Dominant
variable {V : Type} [Fintype V] {M g b J F t : ℝ}

def AllMass (d : V → V → ℝ) :=
  ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 2*(∑ i, ∑ j, p i*p j*d i j) ≤ 1

theorem Site.all_mass (c : V → Site) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    AllMass (fun i j => table t (c i) (c j)) := by
  intro p _ he
  have hi (i j : V) : 2*(p i*p j*table t (c i) (c j)) = p i*p j -
      p i*x t (c i)*(p j*x t (c j)) - (1-t^2)*(p i*y (c i)*(p j*y (c j))) := by
    linarith only [congrArg (fun a => p i*p j*a) (gram t (c i) (c j))]
  have hD : 0 ≤ 1-t^2 := by nlinarith only [ht,hu]
  rw [mul_sum]
  simp only [mul_sum,hi,sum_sub_distrib]
  simp only [← mul_sum,← sum_mul,he,one_pow,←sq]
  exact (sub_le_self _ (mul_nonneg hD (sq_nonneg _))).trans (sub_le_self _ (sq_nonneg _))

namespace Graph
variable {G : Graph V} {c : V → Bool} {S : Finset V} {d : V → V → ℝ}

theorem score_congr {k : V → V → ℝ} (h : ∀ i j, 0 < G.w i j → d i j = k i j) :
    G.score d = G.score k := by
  have he (i j : V) : G.w i j*d i j = G.w i j*k i j := by
    rcases (G.nn i j).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    · rw [h i j e]
  simp only [score,he]

theorem score_active {k : V → V → ℝ}
    (h : ∀ i j, 0 < G.deg i → 0 < G.deg j → d i j = k i j) :
    G.score d = G.score k :=
  score_congr fun i j he => h i j (he.trans_le (G.wt_deg _ _))
    (he.trans_le ((G.sym i j).trans_le (G.wt_deg _ _)))

variable [DecidableEq V]

theorem Free.independent (h : G.Free M c S) : G.Ind S := by
  intro i hi j hj
  by_cases hij : i=j
  · subst j; exact G.diag _
  let y := put (fun _ : V => 0) i 1
  let z := put y j 1
  have hc : Corner z := by
    intro k
    by_cases hki : k=i <;> by_cases hkj : k=j <;> simp [z,put,y,hki,hkj,hij]
  have he : G.cut (flip c z) = M := by
    refine h _ fun k hk => ?_
    have hki : k ≠ i := fun e => hk (e.symm ▸ hi)
    have hkj : k ≠ j := fun e => hk (e.symm ▸ hj)
    simp [flip,z,y,put,hki,hkj]
  have hl : (G.loss M c).val y = 0 := by
    rw [Quad.point,loss_zero h.best]
    exact zero_add _ |>.trans (mem_tied.mp (h.subset hi))
  have hyj : y j = 0 := put_other _ _ (Ne.symm hij)
  have hu : (G.loss M c).partialAt y j = 2*G.signed c i j := by
    rw [Quad.partialAt,dot_put]
    have hz : (G.loss M c).l j = 0 := mem_tied.mp (h.subset hj)
    rw [hz,(G.loss M c).sym j i]
    simp [dot,loss]
  have hz : (G.loss M c).val z = 0 := by
    rw [G.loss_eq,switch_corner c hc]
    exact sub_eq_zero.mpr he.symm
  rw [Quad.update,hl,hyj,hu] at hz
  unfold signed at hz
  split at hz <;> linarith only [hz]

def sites (c : V → Bool) (S : Finset V) (i : V) :=
  if i ∈ S then Site.tip else Site.base (c i)

def placement (c : V → Bool) (S : Finset V) (t : ℝ) (i j : V) :=
  Site.table t (sites c S i) (sites c S j)

def repaint (c : V → Bool) (S : Finset V) (k : Bool) (i : V) := if i ∈ S then k else c i

theorem Free.repaint (h : G.Free M c S) (k : Bool) :
    G.cut (Graph.repaint c S k) = M := h _ (fun _ hi => if_neg hi)

theorem Free.edge (h : G.Free M c S) (t : ℝ) (i j : V) (he : 0 < G.w i j) :
    placement c S t i j = (1-t^2)/2*(sep (Graph.repaint c S false) i j +
      sep (Graph.repaint c S true) i j) + cap t*(ind S i + ind S j) := by
  by_cases hi : i ∈ S
  · have hj : j ∉ S := fun hj => he.ne' (h.independent i hi j hj)
    cases cj : c j <;>
      simp [placement,sites,Site.base,Site.table,hi,hj,cj,sep,Graph.repaint,cap,ind,masked] <;> ring
  · by_cases hj : j ∈ S
    · cases ci : c i <;>
        simp [placement,sites,Site.base,Site.table,hi,hj,ci,sep,Graph.repaint,cap,ind,masked] <;> ring
    · cases ci : c i <;> cases cj : c j <;>
        simp [placement,sites,Site.base,Site.table,hi,hj,ci,cj,sep,Graph.repaint,cap,ind,masked] <;> ring

theorem Free.placement_score (h : G.Free M c S) (t : ℝ) :
    G.score (placement c S t) = profile M (∑ i ∈ S, G.deg i) t := by
  rw [score_congr (h.edge t),G.score_add,G.score_mul,G.score_add,G.score_mul,G.score_both,dot_ind]
  have h₁ := h.repaint true
  have h₂ := h.repaint false
  unfold cut at h₁ h₂
  rw [h₁,h₂]
  unfold profile cap
  ring

theorem Regime.radius_bound (h : G.Regime M g b J) (hF : G.FreeMax M F) :
    0 ≤ radius M F ∧ radius M F ≤ 1/2 := by
  have hd := h.den hF
  exact ⟨div_nonneg hF.nn (by positivity), (div_le_iff₀ (by positivity)).mpr
    (by linarith only [h.free_mag hF,hF.nn])⟩

theorem Regime.attained (h : G.Regime M g b J) (hF : G.FreeMax M F) :
    ∃ d : V → V → ℝ, Four d ∧ AllMass d ∧ G.score d = peak M F := by
  obtain ⟨c,S,hc,hw⟩ := hF.att
  obtain ⟨ht,hu⟩ := h.radius_bound hF
  refine ⟨placement c S (radius M F),Site.four_pull (sites c S) ht hu,
    Site.all_mass (sites c S) ht hu,?_⟩
  rw [hc.placement_score,hw,profile_max (h.den hF)]

#print axioms Site.all_mass
#print axioms Free.independent
#print axioms Regime.attained
end Graph
end Dominant
