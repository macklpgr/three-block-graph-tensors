import DomParameters

/-! # A near-bipartite graph with positive free weight and no dominant edge

Vertices 0,1 and 2,3 span a weighted square. Vertex 4 is joined to 0 and 2.
-/
open Finset
noncomputable section
namespace Dominant.Example

def graph : Graph (Fin 5) where
  w i j := if i.val=j.val then 0 else if i.val=4 ∨ j.val=4 then
    if i.val=0 ∨ i.val=2 ∨ j.val=0 ∨ j.val=2 then 1 else 0
    else if i.val<2 ↔ j.val<2 then 0 else 8388608
  diag := by intro i; simp
  sym := by
    intro i j
    simp only [eq_comm (a:=i.val) (b:=j.val),or_comm (a:=i.val=4) (b:=j.val=4),
      iff_comm (a:=i.val<2) (b:=j.val<2),
      show (i.val=0 ∨ i.val=2 ∨ j.val=0 ∨ j.val=2) ↔ (j.val=0 ∨ j.val=2 ∨ i.val=0 ∨ i.val=2) by tauto]
  nn := by intro i j; split_ifs <;> norm_num

theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

theorem total : graph.total = 33554434 := by
  norm_num [Graph.total,Graph.deg,graph,sum5]
  simp +decide
  norm_num

theorem light (i j : Fin 5) : 4*graph.w i j < graph.total := by
  rw [total]
  simp only [graph]
  split_ifs <;> norm_num

theorem fifth : graph.deg 4 = 2 := by norm_num [Graph.deg,graph,sum5]; simp +decide; norm_num

theorem score (c : Fin 5 → Bool) :
    graph.cut c =
      8388608*(sep c 0 2 + sep c 0 3 + sep c 1 2 + sep c 1 3) + sep c 0 4 + sep c 2 4 := by
  have he (i j : Fin 5) : sep c i j = sep c j i := by simp [sep,eq_comm]
  norm_num [Graph.cut,Graph.score,graph,sum5]
  simp +decide
  rw [he 2 0,he 2 1,he 3 0,he 3 1,he 4 0,he 4 2]
  ring

set_option maxHeartbeats 800000 in
theorem gap : graph.CutGap 33554433 1 := by
  intro c
  rw [score]
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;>
    cases h4 : c 4 <;> norm_num [sep,h0,h1,h2,h3,h4]

def cut (i : Fin 5) := decide (2 ≤ i.val)

theorem free : graph.Free 33554433 cut {4} := by
  intro c hc
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  rw [score]
  cases h4 : c 4 <;> norm_num [sep,h0,h1,h2,h3,h4,cut]

theorem maximum : graph.FreeMax 33554433 2 := by
  refine ⟨?_,cut,{4},free,by rw [sum_singleton,fifth]⟩
  intro c S hs
  have he := hs.sharp_bound
  rw [total] at he
  exact he.trans (by norm_num)

theorem nonzero :
    (∃ d : Fin 5 → Fin 5 → ℝ, Four d ∧ AllMass d ∧
      graph.score d = 33554433 + 1/134217728) ∧
    ∀ d : Fin 5 → Fin 5 → ℝ, Four d → graph.score d ≤ 33554433 + 1/134217728 := by
  have hh := Graph.maximum (by norm_num : (0:ℝ)<1) (by rw [total]; norm_num) gap
    (by rw [total]; norm_num) maximum
  norm_num at hh ⊢
  exact hh

#print axioms light
#print axioms maximum
#print axioms nonzero
end Dominant.Example
