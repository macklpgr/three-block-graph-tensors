import DomQuad

/-! # A low expected deficit forces the nearest corner to be optimal -/
open Finset
noncomputable section
namespace Dominant

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → ℝ} {g : ℝ}

def HalfCube {V : Type} (x : V → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1/2

omit [Fintype V] [DecidableEq V] in
theorem HalfCube.cube (hx : HalfCube x) : Cube x :=
  fun i => ⟨(hx i).1,(hx i).2.trans (by norm_num)⟩

omit [Fintype V] [DecidableEq V] in
theorem HalfCube.twice (hx : HalfCube x) : Cube (fun i => 2*x i) :=
  fun i => ⟨by linarith only [(hx i).1],by linarith only [(hx i).2]⟩

def masked (x : V → ℝ) (S : Finset V) (i : V) := if i ∈ S then x i else 0

def clearAt (x : V → ℝ) (S : Finset V) (i : V) := if i ∈ S then 0 else x i

omit [Fintype V] in
theorem Cube.clear (hx : Cube x) (S : Finset V) : Cube (clearAt x S) := by
  intro i
  unfold clearAt
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact hx i

namespace Quad

def Gap (Q : Quad V) (g : ℝ) := ∀ y, Corner y → Q.val y = 0 ∨ g ≤ Q.val y

variable {Q : Quad V}

theorem Gap.nonnegative (h : Q.Gap g) (hg : 0 < g) (hx : Cube x) : 0 ≤ Q.val x := by
  refine Q.cube (fun y hy => ?_) hx
  exact (h y hy).elim (fun he => he.ge) (fun he => hg.le.trans he)

theorem Gap.mixed_zero (h : Q.Gap g) (hg : 0 < g)
    (hx : Cube x) (hf : Q.val x < g/4) {i j : V} (hij : i ≠ j)
    (hi : x i = 1/2) (hj : x j = 1/2) : Q.K i j = 0 := by
  let S := univ.filter fun k => k ≠ i ∧ k ≠ j
  obtain ⟨y,hy,hout,hle⟩ := Q.round x S (b:=1) (fun k _ => hx k)
  have yi : y i = 1/2 := (hout i (by simp [S])).trans hi
  have yj : y j = 1/2 := (hout j (by simp [S])).trans hj
  let z (s t : ℝ) := put (put y i s) j t
  have hz {s t : ℝ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1) :
      Q.val (z s t) = 0 ∨ g ≤ Q.val (z s t) := by
    apply h
    intro k
    unfold z
    by_cases hk : k=j
    · subst k; rwa [put_self]
    rw [put_other _ _ hk]
    by_cases hki : k=i
    · subst k; rwa [put_self]
    rw [put_other _ _ hki]
    exact hy k (by simp [S,hki,hk])
  have e₀ (s : ℝ) : 2*Q.val (put y i s) = Q.val (z s 0) + Q.val (z s 1) :=
    Q.half _ ((put_other y s hij.symm).trans yj)
  have es : Q.val (z 0 0) + Q.val (z 0 1) + Q.val (z 1 0) + Q.val (z 1 1) < g := by
    linarith only [e₀ 0,e₀ 1,Q.half y yi,hle,hf]
  have he : Q.val (z 1 1) - Q.val (z 1 0) - Q.val (z 0 1) + Q.val (z 0 0) = 2*Q.K i j :=
    Q.mixed y i j
  have h₀ : (0:ℝ)=0 ∨ (0:ℝ)=1 := .inl rfl
  have h₁ : (1:ℝ)=0 ∨ (1:ℝ)=1 := .inr rfl
  rcases hz h₀ h₀ with a|a <;> rcases hz h₀ h₁ with b|b <;>
    rcases hz h₁ h₀ with c|c <;> rcases hz h₁ h₁ with d|d <;>
    linarith only [a,b,c,d,es,he,hg]

theorem Gap.modal (h : Q.Gap g) (hg : 0 < g) (hx : HalfCube x)
    (hf : Q.val x < g/4) : Q.c = 0 := by
  obtain ⟨y,hy,_,hle⟩ := Q.round x univ (b:=1/2) (fun k _ => hx k)
  have hy' : HalfCube y := by
    intro i
    rcases hy i (mem_univ _) with e|e <;> rw [e] <;> norm_num
  have hb : bil Q.K y y = 0 := by
    rw [bil_expand]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hij : i=j
    · subst j; rw [Q.diag]; ring
    rcases hy i (mem_univ _) with hi|hi
    · rw [hi]; ring
    rcases hy j (mem_univ _) with hj|hj
    · rw [hj]; ring
    rw [h.mixed_zero hg hy'.cube (hle.trans_lt hf) hij hi hj]
    ring
  have hz := h.nonnegative hg hy'.twice
  rw [val,dot_scale,bil_scale,hb] at hz
  have hc := h (fun _ => 0) (fun _ => .inl rfl)
  rw [zero] at hc
  rw [val,hb] at hle
  exact hc.resolve_right (by linarith only [hle,hz,hf,hg])

theorem Gap.linear (h : Q.Gap g) (hg : 0 < g) (hc : Q.c = 0) (hx : HalfCube x) :
    dot Q.l x ≤ 2*Q.val x := by
  have hz := h.nonnegative hg hx.twice
  rw [double,hc] at hz
  linarith only [hz]

theorem Gap.clear (h : Q.Gap g) (hg : 0 < g) (hx : Cube x) (S : Finset V)
    (hs : ∑ i ∈ S, x i ≤ 1) :
    (1-∑ i ∈ S, x i)*Q.val (clearAt x S) ≤ Q.val x := by
  induction S using Finset.induction_on with
  | empty =>
    have e : clearAt x ∅ = x := by ext; simp [clearAt]
    simp [e]
  | @insert i S hi ih =>
    rw [sum_insert hi] at hs ⊢
    have hpos := sum_nonneg (s:=S) (fun i _ => (hx i).1)
    have hs' : ∑ j ∈ S, x j ≤ 1 := by linarith only [hs,(hx i).1]
    let y := clearAt x S
    have hy := hx.clear S
    have hyi : y i = x i := if_neg hi
    have he : put y i 0 = clearAt x (insert i S) := by
      ext k
      by_cases hki : k=i
      · simp [hki,put,clearAt]
      · simp [put,hki,y,clearAt]
    have hu : (1-x i)*Q.val (clearAt x (insert i S)) ≤ Q.val (clearAt x S) := by
      have e := Q.interp y i
      rw [hyi,he] at e
      exact (le_add_of_nonneg_right (mul_nonneg (hx i).1
        (h.nonnegative hg (hy.put i ⟨zero_le_one,le_rfl⟩)))).trans_eq e.symm
    have hw : 1-(x i+∑ j ∈ S, x j) ≤ (1-∑ j ∈ S, x j)*(1-x i) := by
      linarith only [mul_nonneg (hx i).1 hpos]
    exact (mul_le_mul_of_nonneg_right hw (h.nonnegative hg (hx.clear _))).trans
      ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left hu
        (sub_nonneg.mpr hs')).trans (ih hs')))

#print axioms round
#print axioms mixed
#print axioms Gap.modal
#print axioms Gap.clear
end Quad
end Dominant
