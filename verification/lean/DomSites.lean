import DomSupport

/-! # Tight three- and four-point mass tests determine the geometry -/
noncomputable section
namespace Dominant
variable {V : Type} {d : V → V → ℝ} {i j a b : V}
namespace Four

theorem move (h : Four d) (hi : d a i = 0) (j : V) : d i j = d a j := by
  have h₁ := h.triangle a i j
  have h₂ := h.triangle i a j
  rw [h.sym i a,hi] at h₂
  linarith only [hi,h₁,h₂]

theorem move2 (h : Four d) (hi : d a i = 0) (hj : d b j = 0) : d i j = d a b := by
  rw [h.move hi,h.sym a j,h.move hj,h.sym b a]
end Four

namespace Frame
variable (A : Frame d)

def p := 1/(2*(1+A.t))

def mass := A.t/(1+A.t)

theorem pnn : 0 ≤ A.p := by have ht := A.tn; unfold p; positivity

theorem mnn : 0 ≤ A.mass := by have ht := A.tn; unfold mass; positivity

theorem mass_eq : A.p+A.p+A.mass = 1 := by
  have ht := A.tn
  unfold mass p
  field_simp
  ring

theorem mass_le : A.mass ≤ A.t := by
  have ht := A.tn
  unfold mass
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [sq_nonneg A.t])

theorem mass_pos (ht : 0 < A.t) : 0 < A.mass := by unfold mass; positivity

variable {A}

theorem tight_test (hi : A.u i = cap A.t) :
    4*(A.p*A.p*A.D + A.p*A.mass*d A.a i + A.p*A.mass*d A.b i) = 1 := by
  rw [add_assoc,← mul_add,A.both,hi,A.param]
  have ht := A.tn
  unfold mass p cap
  field_simp
  ring

theorem balanced_test (ht : 0 < A.t) (hi : A.u i = cap A.t) :
    d A.a i = d A.b i := by
  let l := A.mass * (d A.a i-d A.b i)/2
  have hb : -1 ≤ d A.a i-d A.b i ∧ d A.a i-d A.b i ≤ 1 := by
    constructor <;> linarith only [A.ok.nn A.a i,A.ok.nn A.b i,A.ok.le A.a i,A.ok.le A.b i]
  have hlo : 0 ≤ A.p+l := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_left hb.1 A.mnn,A.mass_eq,A.mass_le,A.small]
  have hhi : 0 ≤ A.p-l := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_left hb.2 A.mnn,A.mass_eq,A.mass_le,A.small]
  have he := A.ok.mass A.a A.b i i (A.p+l) (A.p-l) A.mass 0 hlo hhi A.mnn le_rfl
    (by linarith only [A.mass_eq])
  rw [A.pair] at he
  have hq : A.mass*(d A.a i-d A.b i) = 2*l := by unfold l; ring
  have h0 : l^2 ≤ 0 := by
    linarith only [he,tight_test hi,congrArg (fun x => l*x) hq,
      mul_le_mul_of_nonneg_right A.le_one (sq_nonneg l)]
  have hz := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  rw [hz,mul_zero] at hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (A.mass_pos ht).ne')

theorem arms (ht : 0 < A.t) (hi : A.u i = cap A.t) :
    d A.a i = (1+A.t)/2 ∧ d A.b i = (1+A.t)/2 := by
  have he := A.both i
  rw [hi,cap,A.param] at he
  constructor <;> linarith only [he,balanced_test ht hi]

theorem collapse (ht : 0 < A.t) (hi : A.u i = cap A.t) (hj : A.u j = cap A.t) :
    d i j = 0 := by
  have he := A.ok.mass A.a A.b i j A.p A.p (A.mass/2) (A.mass/2) A.pnn A.pnn
    (by linarith only [A.mnn]) (by linarith only [A.mnn]) (by linarith only [A.mass_eq])
  rw [A.pair] at he
  apply le_antisymm _ (A.ok.nn _ _)
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos (A.mass_pos ht))
  linarith only [he,tight_test hi,tight_test hj]

def Models (A : Frame d) (i : V) : Site → Prop
  | .left => d A.a i = 0
  | .right => d A.b i = 0
  | .tip => 0 < A.t ∧ A.u i = cap A.t

theorem Models.pair {x y : Site} (hi : A.Models i x) (hj : A.Models j y) :
    d i j = Site.table A.t x y := by
  cases x <;> cases y <;> simp only [Models,Site.table] at hi hj ⊢
  · exact (A.ok.move2 hi hj).trans (A.ok.diag _)
  · exact (A.ok.move2 hi hj).trans (A.pair.trans A.param)
  · exact (A.ok.move hi j).trans (arms hj.1 hj.2).1
  · exact (A.ok.move2 hi hj).trans ((A.ok.sym _ _).trans (A.pair.trans A.param))
  · exact (A.ok.move2 hi hj).trans (A.ok.diag _)
  · exact (A.ok.move hi j).trans (arms hj.1 hj.2).2
  · exact (A.ok.sym _ _).trans ((A.ok.move hj i).trans (arms hi.1 hi.2).1)
  · exact (A.ok.sym _ _).trans ((A.ok.move hj i).trans (arms hi.1 hi.2).2)
  · exact collapse hi.1 hi.2 hj.2

#print axioms balanced_test
#print axioms collapse
#print axioms Models.pair
end Frame
end Dominant
