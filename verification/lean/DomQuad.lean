import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Deterministic rounding for multiaffine quadratics on a finite cube -/
open Finset
noncomputable section
namespace Dominant

def dot {V : Type} [Fintype V] (u v : V → ℝ) := ∑ i, u i*v i

def bil {V : Type} [Fintype V] (K : V → V → ℝ) (u v : V → ℝ) :=
  ∑ i, u i * dot (K i) v

structure Quad (V : Type) where
  c : ℝ
  l : V → ℝ
  K : V → V → ℝ
  sym : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 0

def Cube {V : Type} (x : V → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Corner {V : Type} (x : V → ℝ) := ∀ i, x i = 0 ∨ x i = 1

variable {V : Type} [Fintype V]

def Quad.val (Q : Quad V) (x : V → ℝ) := Q.c + dot Q.l x + bil Q.K x x

theorem bil_expand (K : V → V → ℝ) (u v : V → ℝ) :
    bil K u v = ∑ i, ∑ j, K i j*u i*v j := by
  unfold bil dot
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bil_sym {K : V → V → ℝ} (h : ∀ i j, K i j = K j i) (u v : V → ℝ) :
    bil K u v = bil K v u := by
  rw [bil_expand,bil_expand,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i]; ring

theorem dot_scale (u v : V → ℝ) (t : ℝ) :
    dot u (fun i => t*v i) = t*dot u v := by
  unfold dot
  simp_rw [mul_left_comm (u _) t]
  rw [← mul_sum]

theorem bil_scale (K : V → V → ℝ) (x : V → ℝ) (t : ℝ) :
    bil K (fun i => t*x i) (fun i => t*x i) = t^2 * bil K x x := by
  have e (i : V) : t*x i * dot (K i) (fun j => t*x j) = t^2 * (x i * dot (K i) x) := by
    rw [dot_scale]; ring
  simp only [bil,e,← mul_sum]

theorem Quad.double (Q : Quad V) (x : V → ℝ) :
    Q.val (fun i => 2*x i) = 4*Q.val x - 3*Q.c - 2*dot Q.l x := by
  rw [Quad.val,Quad.val,dot_scale,bil_scale]
  ring

theorem Quad.zero (Q : Quad V) : Q.val (fun _ => 0) = Q.c := by
  simp [Quad.val,dot,bil]

variable [DecidableEq V]

def put (x : V → ℝ) (i : V) (t : ℝ) (j : V) := if j=i then t else x j

omit [Fintype V] in
theorem put_self (x : V → ℝ) (i : V) (t : ℝ) : put x i t i = t := by simp [put]

omit [Fintype V] in
theorem put_other {i j : V} (x : V → ℝ) (t : ℝ) (h : j ≠ i) :
    put x i t j = x j := if_neg h

omit [Fintype V] in
theorem Cube.put {x : V → ℝ} (hx : Cube x) (i : V) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    Cube (put x i t) := by
  intro j
  unfold Dominant.put
  split
  · exact ht
  · exact hx j

theorem dot_put (u x : V → ℝ) (i : V) (t : ℝ) :
    dot u (put x i t) = dot u x + (t-x i)*u i := by
  have e (j : V) : u j * put x i t j = u j*x j + (if j=i then (t-x i)*u i else 0) := by
    by_cases h : j=i
    · subst j; rw [put_self,if_pos rfl]; ring
    · rw [put_other _ _ h,if_neg h,add_zero]
  simp only [dot,e,sum_add_distrib,Fintype.sum_ite_eq']

theorem bil_put (K : V → V → ℝ) (x y : V → ℝ) (i : V) (t : ℝ) :
    bil K (put x i t) y = bil K x y + (t-x i)*dot (K i) y := by
  have e (j : V) : put x i t j * dot (K j) y =
      x j * dot (K j) y + (if j=i then (t-x i)*dot (K i) y else 0) := by
    by_cases h : j=i
    · subst j; rw [put_self,if_pos rfl]; ring
    · rw [put_other _ _ h,if_neg h,add_zero]
  simp only [bil,e,sum_add_distrib,Fintype.sum_ite_eq']

namespace Quad

def partialAt (Q : Quad V) (x : V → ℝ) (i : V) := Q.l i + 2*dot (Q.K i) x

theorem update (Q : Quad V) (x : V → ℝ) (i : V) (t : ℝ) :
    Q.val (put x i t) = Q.val x + (t-x i)*Q.partialAt x i := by
  rw [val,val,bil_put,bil_sym Q.sym x (put x i t),bil_put,dot_put,dot_put,Q.diag,partialAt]
  ring

theorem interp (Q : Quad V) (x : V → ℝ) (i : V) :
    Q.val x = (1-x i)*Q.val (put x i 0) + x i*Q.val (put x i 1) := by
  rw [update,update]; ring

theorem half (Q : Quad V) (x : V → ℝ) {i : V} (h : x i = 1/2) :
    2*Q.val x = Q.val (put x i 0) + Q.val (put x i 1) := by
  rw [update,update,h]; ring

theorem mixed (Q : Quad V) (x : V → ℝ) (i j : V) :
    Q.val (put (put x i 1) j 1) - Q.val (put (put x i 1) j 0) -
    Q.val (put (put x i 0) j 1) + Q.val (put (put x i 0) j 0) = 2*Q.K i j := by
  rw [update,update _ _ j 0,update _ _ j 1,update _ _ j 0]
  simp only [partialAt,dot_put,Q.sym j i]
  ring

theorem point (Q : Quad V) (i : V) :
    Q.val (put (fun _ => 0) i 1) = Q.c + Q.l i := by
  rw [update,zero]
  simp [partialAt,dot]

/-- Push the coordinates in S to endpoints without increasing the value. -/
theorem round (Q : Quad V) (x : V → ℝ) (S : Finset V) {b : ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ b) :
    ∃ y : V → ℝ, (∀ i ∈ S, y i = 0 ∨ y i = b) ∧
      (∀ i ∉ S, y i = x i) ∧ Q.val y ≤ Q.val x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,by simp,by simp,le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨y,hy,hout,hle⟩ := ih (fun k hk => hx k (mem_insert_of_mem hk))
    have hyi := hout i hi
    have h : ∃ t : ℝ, (t = 0 ∨ t = b) ∧ Q.val (put y i t) ≤ Q.val y := by
      rcases le_total 0 (Q.partialAt y i) with h|h
      · refine ⟨0,.inl rfl,?_⟩
        rw [update]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hyi ▸ (hx i (mem_insert_self _ _)).1)) h)
      · refine ⟨b,.inr rfl,?_⟩
        rw [update]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hyi ▸ (hx i (mem_insert_self _ _)).2)) h)
    obtain ⟨t,ht,hv⟩ := h
    refine ⟨put y i t,fun k hk => ?_,fun k hk => ?_,hv.trans hle⟩
    · by_cases e : k=i
      · subst k; rwa [put_self]
      · rw [put_other _ _ e]; exact hy k (mem_of_mem_insert_of_ne hk e)
    · have hki : k ≠ i := fun e => hk (e.symm ▸ mem_insert_self i S)
      rw [put_other _ _ hki]
      exact hout k (fun h => hk (mem_insert_of_mem h))

theorem cube (Q : Quad V) (h : ∀ y, Corner y → 0 ≤ Q.val y) {x : V → ℝ} (hx : Cube x) :
    0 ≤ Q.val x := by
  obtain ⟨y,hy,_,hle⟩ := Q.round x univ (b:=1) (fun i _ => hx i)
  exact (h _ fun i => hy i (mem_univ i)).trans hle

end Quad
end Dominant
