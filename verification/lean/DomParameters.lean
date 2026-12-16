import DomExact

/-! # Canonical cut parameters, the free-degree bound and the bipartite case -/
open Finset
noncomputable section
namespace Dominant.Graph
variable {V : Type} [Fintype V] {G : Graph V} {M g F : ℝ} {c : V → Bool} {S : Finset V}

def MaximumCut (G : Graph V) (M : ℝ) := (∃ c, G.cut c = M) ∧ ∀ c, G.cut c ≤ M

theorem maximum_exists (G : Graph V) : ∃ M, G.MaximumCut M := by
  classical
  obtain ⟨c,_,he⟩ := exists_max_image univ G.cut univ_nonempty
  exact ⟨G.cut c,⟨c,rfl⟩,fun i => he i (mem_univ _)⟩

theorem MaximumCut.free_exists (h : G.MaximumCut M) : ∃ F, G.FreeMax M F := by
  classical
  let X := (univ : Finset (Finset V)).filter (fun S => ∃ c, G.Free M c S)
  have he : X.Nonempty := by
    obtain ⟨c,hc⟩ := h.1
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,c,?_⟩⟩
    intro d hd
    rw [show d = c from funext (fun i => hd i (by simp)),hc]
  obtain ⟨S,hS,hu⟩ := exists_max_image X (fun T => ∑ i ∈ T, G.deg i) he
  obtain ⟨c,hc⟩ := (mem_filter.mp hS).2
  exact ⟨_,fun d T hd => hu T (mem_filter.mpr ⟨mem_univ _,d,hd⟩),c,S,hc,rfl⟩

theorem MaximumCut.gap (h : G.MaximumCut M) (hb : M < G.total) :
    ∃ g, 0 < g ∧ g ≤ G.total-M ∧ G.CutGap M g := by
  classical
  let X := univ.filter (fun c : V → Bool => G.cut c < M)
  by_cases hx : X.Nonempty
  · obtain ⟨c,hc,he⟩ := exists_max_image X G.cut hx
    have ht := (mem_filter.mp hc).2
    refine ⟨min (G.total-M) (M-G.cut c),lt_min (sub_pos.mpr hb) (sub_pos.mpr ht),
      min_le_left _ _,fun d => ?_⟩
    rcases (h.2 d).eq_or_lt with hd|hd
    · exact .inl hd
    · exact .inr ((he d (mem_filter.mpr ⟨mem_univ _,hd⟩)).trans
        (le_sub_comm.mpr (min_le_right _ _)))
  · refine ⟨G.total-M,sub_pos.mpr hb,le_rfl,fun d => .inl ?_⟩
    exact (h.2 d).eq_or_lt.resolve_right
      (fun hd => hx ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)

def uncut (G : Graph V) (c : V → Bool) : Graph V where
  w := G.same c
  sym := by intro i j; simp [same,eq_comm (a:=c i) (b:=c j),G.sym i j]
  nn := by intro i j; unfold same; split; exact G.nn i j; exact le_rfl
  diag := by intro i; simp [same,G.diag]

theorem uncut_weight (G : Graph V) (c : V → Bool) :
    (G.uncut c).total = G.total-G.cut c := by
  change (∑ i, G.uncutDeg c i)/2 = _
  rw [G.uncut_total]
  ring

theorem Ind.degree (h : G.Ind S) : (∑ i ∈ S, G.deg i) ≤ G.total := by
  classical
  let c (i : V) := decide (i ∈ S)
  have he (i j : V) (hw : 0 < G.w i j) : ind S i + ind S j = sep c i j := by
    by_cases hi : i ∈ S
    · have hj : j ∉ S := fun hj => hw.ne' (h i hi j hj)
      simp [ind,masked,sep,c,hi,hj]
    · by_cases hj : j ∈ S <;> simp [ind,masked,sep,c,hi,hj]
  rw [← dot_ind,← G.score_both,score_congr he]
  exact G.cut_le _

theorem Free.sharp_bound (h : G.Free M c S) : (∑ i ∈ S, G.deg i) ≤ 2*(G.total-M) := by
  classical
  have hu : (G.uncut c).Ind S := by
    intro i hi j hj
    simp [uncut,same,h.independent i hi j hj]
  have he : (∑ i ∈ S, G.deg i) = 2*(∑ i ∈ S, (G.uncut c).deg i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => tied_degree (h.subset hi)
  rw [he,← h.best,← G.uncut_weight]
  exact mul_le_mul_of_nonneg_left hu.degree (by norm_num)

theorem FreeMax.sharp_bound (h : G.FreeMax M F) : F ≤ 2*(G.total-M) := by
  obtain ⟨_,_,hc,rfl⟩ := h.att
  exact hc.sharp_bound

theorem parameters (G : Graph V) :
    ∃ M F, G.MaximumCut M ∧ G.FreeMax M F ∧ 0 ≤ F ∧ F ≤ 2*(G.total-M) ∧
      (M = G.total ∨ ∃ g, 0 < g ∧ g ≤ G.total-M ∧ G.CutGap M g) := by
  obtain ⟨M,hM⟩ := G.maximum_exists
  obtain ⟨F,hF⟩ := hM.free_exists
  obtain ⟨c,hc⟩ := hM.1
  exact ⟨M,F,hM,hF,hF.nn,hF.sharp_bound,(hc.symm.trans_le (G.cut_le c)).eq_or_lt.imp_right
    (fun hb => hM.gap hb)⟩

theorem bipartite (h : G.MaximumCut G.total) :
    (∃ d : V → V → ℝ, Four d ∧ AllMass d ∧ G.score d = G.total) ∧
    ∀ d : V → V → ℝ, Four d → G.score d ≤ G.total := by
  obtain ⟨c,hc⟩ := h.1
  let f (i : V) := Site.base (c i)
  have he : (fun i j => Site.table 0 (f i) (f j)) = sep c := by
    ext i j
    cases ci : c i <;> cases cj : c j <;> simp [f,Site.base,Site.table,ci,cj,sep]
  exact ⟨⟨_,Site.four_pull f le_rfl (by norm_num),Site.all_mass f le_rfl (by norm_num),
    by rw [he]; exact hc⟩,fun _ hd => (G.score_diameter hd.le).trans_eq (mul_one _)⟩

#print axioms parameters
#print axioms Free.sharp_bound
#print axioms bipartite
end Dominant.Graph
