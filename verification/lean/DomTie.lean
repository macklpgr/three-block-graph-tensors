import DomGraph

/-! # Single-vertex and two-vertex switches at an optimal cut -/
open Finset
noncomputable section
namespace Dominant.Graph

variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
    {M g F : ℝ} {c : V → Bool} {i j : V}

structure Opt (G : Graph V) (M g : ℝ) (c : V → Bool) : Prop where
  gap : G.CutGap M g
  positive : 0 < g
  best : G.cut c = M

def Ind (G : Graph V) (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, G.w i j = 0

def conflict (G : Graph V) (c : V → Bool) (i j : V) :=
  i ∈ G.tied c ∧ j ∈ G.tied c ∧ 0 < G.w i j

instance (G : Graph V) (c : V → Bool) (i j : V) : Decidable (G.conflict c i j) := by
  unfold conflict; infer_instance

def flag (G : Graph V) (c : V → Bool) (i j : V) := if G.conflict c i j then (1:ℝ) else 0

omit [DecidableEq V] in
theorem mem_tied : i ∈ G.tied c ↔ G.delta c i = 0 := by simp [tied]

omit [DecidableEq V] in
theorem tied_degree (hi : i ∈ G.tied c) : G.deg i = 2*G.uncutDeg c i :=
  sub_eq_zero.mp (mem_tied.mp hi)

omit [DecidableEq V] in
theorem tied_total (G : Graph V) (c : V → Bool) :
    (∑ i ∈ G.tied c, G.deg i) ≤ 4*(G.total-G.cut c) := by
  have he : ∑ i ∈ G.tied c, G.deg i = 2*∑ i ∈ G.tied c, G.uncutDeg c i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => tied_degree hi
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ (G.tied c))
    (fun i _ _ => G.uncut_nn c i)
  rw [G.uncut_total] at hu
  linarith only [he,hu]

omit [DecidableEq V] in
theorem tied_max (hi : i ∈ G.tied c) : G.deg i ≤ 4*(G.total-G.cut c) :=
  (single_le_sum (fun k _ => G.deg_nn k) hi).trans (G.tied_total c)

omit [DecidableEq V] in
theorem loss_zero (h : G.cut c = M) : (G.loss M c).c = 0 := sub_eq_zero.mpr h.symm

theorem Opt.point (h : G.Opt M g c) (i : V) :
    G.delta c i = 0 ∨ g ≤ G.delta c i := by
  have hc : Corner (put (fun _ : V => 0) i 1) := by
    intro k
    by_cases hk : k=i <;> simp [put,hk]
  have hq := h.gap.loss_gap c _ hc
  rwa [Quad.point,loss_zero h.best,zero_add] at hq

theorem Opt.delta_nn (h : G.Opt M g c) (i : V) : 0 ≤ G.delta c i :=
  (h.point i).elim (fun e => e.ge) (fun e => h.positive.le.trans e)

theorem Opt.delta_ge (h : G.Opt M g c) (hi : i ∉ G.tied c) : g ≤ G.delta c i :=
  (h.point i).resolve_left (fun e => hi (mem_tied.mpr e))

theorem Opt.two (h : G.Opt M g c) (hi : i ∈ G.tied c) (hj : j ∈ G.tied c) (hij : i ≠ j) :
    G.signed c i j = 0 ∨ g ≤ 2*G.signed c i j := by
  let y := put (fun _ : V => 0) i 1
  have hc : Corner (put y j 1) := by
    intro k
    by_cases hki : k=i <;> by_cases hkj : k=j <;> simp [put,y,hki,hkj,hij]
  have hl : (G.loss M c).val y = 0 := by
    rw [Quad.point,loss_zero h.best]
    exact zero_add _ |>.trans (mem_tied.mp hi)
  have hyj : y j = 0 := put_other _ _ hij.symm
  have he : (G.loss M c).partialAt y j = 2*G.signed c i j := by
    rw [Quad.partialAt,dot_put]
    have hz : (G.loss M c).l j = 0 := mem_tied.mp hj
    rw [hz,(G.loss M c).sym j i]
    simp [dot,loss]
  have hq := h.gap.loss_gap c _ hc
  rw [Quad.update,hl,hyj,he,sub_zero,one_mul,zero_add] at hq
  exact hq.imp_left (fun e => by linarith only [e])

theorem Opt.edge (h : G.Opt M g c) (he : G.conflict c i j) :
    c i = c j ∧ g ≤ 2*G.w i j := by
  obtain ⟨hi,hj,hw⟩ := he
  have hij : i ≠ j := fun e => hw.ne' (e ▸ G.diag _)
  have hx := h.two hi hj hij
  unfold signed at hx
  by_cases hc : c i = c j
  · rw [if_pos hc] at hx
    exact ⟨hc,hx.resolve_left hw.ne'⟩
  · rw [if_neg hc] at hx
    rcases hx with he|he <;> linarith only [h.positive,hw,he]

theorem Opt.tied_signed (h : G.Opt M g c) (hi : i ∈ G.tied c) (hj : j ∈ G.tied c) :
    G.signed c i j = G.w i j := by
  rcases (G.nn i j).eq_or_lt with e|e
  · simp [signed,← e]
  · exact if_pos (h.edge ⟨hi,hj,e⟩).1

theorem Opt.free (h : G.Opt M g c) {S : Finset V} (hS : S ⊆ G.tied c) (hind : G.Ind S) :
    G.Free M c S := by
  intro d hd
  let x (i : V) := if d i = c i then (0:ℝ) else 1
  have hx : Corner x := by intro i; unfold x; split <;> simp
  have hflip : flip c x = d := by
    ext i
    cases h₁ : c i <;> cases h₂ : d i <;> simp [flip,x,h₁,h₂]
  have hz (i : V) (hi : i ∉ S) : x i = 0 := if_pos (hd i hi)
  have hlin : dot (G.loss M c).l x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · exact mul_eq_zero_of_left (mem_tied.mp (hS hi)) _
    · exact mul_eq_zero_of_right _ (hz i hi)
  have hbil : bil (G.loss M c).K x x = 0 := by
    rw [bil_expand]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · change G.signed c i j*x i*x j = 0
        simp [signed,hind i hi j hj]
      · simp [hz j hj]
    · simp [hz i hi]
  have he : (G.loss M c).val x = 0 := by rw [Quad.val,loss_zero h.best,hlin,hbil]; ring
  rw [G.loss_eq,switch_corner c hx,hflip] at he
  exact (sub_eq_zero.mp he).symm

omit [DecidableEq V] in
theorem Free.best {S : Finset V} (h : G.Free M c S) : G.cut c = M :=
  h c (fun _ _ => rfl)

theorem Free.subset {S : Finset V} (h : G.Free M c S) : S ⊆ G.tied c := by
  intro i hi
  let x := put (fun _ : V => 0) i 1
  have hx : Corner x := by intro k; by_cases hk : k=i <;> simp [x,put,hk]
  have he : G.cut (flip c x) = M := by
    refine h _ fun k hk => ?_
    have hki : k ≠ i := fun e => hk (e.symm ▸ hi)
    simp [flip,x,put,hki]
  have hz : (G.loss M c).val x = 0 := by
    rw [G.loss_eq,switch_corner c hx]
    exact sub_eq_zero.mpr he.symm
  rw [Quad.point,loss_zero h.best,zero_add] at hz
  exact mem_tied.mpr hz

theorem Free.bound {S : Finset V} (h : G.Free M c S) :
    (∑ i ∈ S, G.deg i) ≤ 4*(G.total-M) := by
  rw [← h.best]
  exact (sum_le_sum_of_subset_of_nonneg h.subset (fun i _ _ => G.deg_nn i)).trans
    (G.tied_total c)

#print axioms tied_total
#print axioms Opt.edge
#print axioms Opt.free
#print axioms Free.bound
end Dominant.Graph
