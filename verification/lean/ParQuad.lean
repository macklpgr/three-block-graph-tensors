import ParScalar

/-! # Positive semidefiniteness by a split at the least similarity -/
open Finset
noncomputable section
namespace SignedEnergy
variable {V : Type}

def Q (S : Finset V) (f : V → V → ℝ) (w : V → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, f i j*w i*w j

def Sym (f : V → V → ℝ) := ∀ i j, f i j = f j i

def Ultra (f : V → V → ℝ) := ∀ i j k, min (f i k) (f j k) ≤ f i j

variable {f : V → V → ℝ} {S P R : Finset V} {w v : V → ℝ} {m : ℝ} {i : V}

theorem Q.congr (he : ∀ i ∈ S, w i = v i) : Q S f w = Q S f v := by
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [he i hi,he j hj]

theorem Q.nonneg (hf : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ f i j)
    (hw : ∀ i ∈ S, 0 ≤ w i) : 0 ≤ Q S f w :=
  sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (hf i hi j hj) (hw i hi)) (hw j hj)

theorem Q.scale (S : Finset V) (f : V → V → ℝ) (w : V → ℝ) (t : ℝ) :
    Q S f (fun i => t*w i) = t^2*Q S f w := by
  simp only [Q,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Q.const (S : Finset V) (m : ℝ) (w : V → ℝ) :
    Q S (fun _ _ => m) w = m*(∑ i ∈ S, w i)^2 := by
  simp only [Q,← mul_sum,← sum_mul,sq]
  ring

variable [DecidableEq V]

theorem Q.insert (hs : Sym f) (w : V → ℝ) (hi : i ∉ S) :
    Q (insert i S) f w = Q S f w + f i i*(w i)^2 + 2*w i*(∑ j ∈ S, f i j*w j) := by
  have he (j : V) : f j i*w j*w i = w i*(f i j*w j) := by rw [hs]; ring
  have he' (j : V) : f i j*w i*w j = w i*(f i j*w j) := by ring
  simp only [Q,sum_insert hi,sum_add_distrib,he,he',← mul_sum]
  ring

theorem Q.union (hs : Sym f) (w : V → ℝ) (hd : Disjoint P R)
    (hc : ∀ i ∈ P, ∀ j ∈ R, f i j = m) :
    Q (P ∪ R) f w = Q P f w + Q R f w + 2*m*(∑ i ∈ P, w i)*(∑ j ∈ R, w j) := by
  have he : (∑ i ∈ P, ∑ j ∈ R, f i j*w i*w j) = m*(∑ i ∈ P, w i)*(∑ j ∈ R, w j) := by
    rw [mul_sum (s:=P),sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [hc i hi j hj]
  have he' : (∑ j ∈ R, ∑ i ∈ P, f j i*w j*w i) = m*(∑ i ∈ P, w i)*(∑ j ∈ R, w j) := by
    rw [sum_comm]
    refine Eq.trans ?_ he
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring
  simp only [Q,sum_union hd,sum_add_distrib,he,he']
  ring

theorem minimum_pair (hu : Ultra f) (hn : 1 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, ∀ l ∈ S, f i j ≤ f k l := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨⟨i,j⟩,hp,he⟩ := exists_min_image (S ×ˢ S) (fun p => f p.1 p.2)
    (hS.product hS)
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have h (k : V) (hk : k ∈ S) (l : V) (hl : l ∈ S) : f i j ≤ f k l :=
    he (k,l) (mem_product.mpr ⟨hk,hl⟩)
  by_cases e : i=j
  · subst j
    obtain ⟨k,hk,hki⟩ := exists_mem_ne hn i
    have hh : f i k ≤ f i i := by simpa using hu i i k
    exact ⟨i,hi,k,hk,Ne.symm hki,fun _ u _ v => hh.trans (h _ u _ v)⟩
  · exact ⟨i,hi,j,hj,e,h⟩

theorem cluster_split (hs : Sym f) (hu : Ultra f) (hn : 1 < S.card) :
    ∃ P R : Finset V, ∃ m : ℝ, P ⊂ S ∧ R ⊂ S ∧ P ∪ R = S ∧ Disjoint P R ∧
      (∃ i ∈ S, ∃ j ∈ S, f i j = m) ∧ (∀ i ∈ S, ∀ j ∈ S, m ≤ f i j) ∧
      (∀ i ∈ P, ∀ j ∈ R, f i j = m) := by
  obtain ⟨i,hi,j,hj,hij,he⟩ := minimum_pair hu hn
  let m := f i j
  let P := S.filter (fun k => k=i ∨ m < f i k)
  let R := S \ P
  have hP : P ⊆ S := filter_subset _ _
  have hR : R ⊆ S := sdiff_subset
  have hiP : i ∈ P := mem_filter.mpr ⟨hi,.inl rfl⟩
  have hjP : j ∉ P := by simp [P,m,Ne.symm hij]
  have hiR : i ∉ R := fun e => (mem_sdiff.mp e).2 hiP
  refine ⟨P,R,m,⟨hP,fun e => hjP (e hj)⟩,⟨hR,fun e => hiR (e hi)⟩,
    union_sdiff_of_subset hP,disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁),⟨i,hi,j,hj,rfl⟩,he,?_⟩
  intro k hk l hl
  have hl' := hR hl
  have hlo : f i l ≤ m := le_of_not_gt fun e =>
    (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨hl',.inr e⟩)
  apply le_antisymm _ (he k (hP hk) l hl')
  rcases (mem_filter.mp hk).2 with e|e
  · subst k; exact hlo
  · have hh := (hu i l k).trans hlo
    rw [hs l k] at hh
    exact (min_le_iff.mp hh).resolve_left e.not_ge

theorem psd_bound (hs : Sym f) (hu : Ultra f) (w : V → ℝ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, m ≤ f i j) : m*(∑ i ∈ S, w i)^2 ≤ Q S f w := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    rcases le_or_gt S.card 1 with h|h
    · rw [← Q.const]
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
        have e := card_le_one.mp h i hi j hj
        subst j
        linarith only [mul_le_mul_of_nonneg_right (hm i hi i hi) (sq_nonneg (w i))]
    obtain ⟨P,R,l,hP,hR,hS,hd,⟨i,hi,j,hj,he⟩,hl,hc⟩ := cluster_split hs hu h
    have h₁ := ih P hP (m:=l) (fun i u j v => hl i (hP.1 u) j (hP.1 v))
    have h₂ := ih R hR (m:=l) (fun i u j v => hl i (hR.1 u) j (hR.1 v))
    refine (mul_le_mul_of_nonneg_right ((hm i hi j hj).trans_eq he) (sq_nonneg _)).trans ?_
    rw [← hS,Q.union hs w hd hc,sum_union hd]
    linarith only [h₁,h₂]

#print axioms Q.insert
#print axioms cluster_split
#print axioms psd_bound
end SignedEnergy
