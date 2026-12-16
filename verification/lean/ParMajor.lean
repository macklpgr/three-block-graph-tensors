import ParSigned

/-! # Greedy deletion of maximally similar pairs of opposite signs -/
open Finset
noncomputable section
namespace SignedEnergy

structure Good (F : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ F x
  mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → F x ≤ F y

theorem good_B : Good B :=
  ⟨fun _ h _ => B_nn h,fun _ _ _ h _ => B_mono h⟩

theorem good_B2 : Good (fun c => B c ^ 2) :=
  ⟨fun _ _ _ => sq_nonneg _,fun _ _ h e _ => B_sq_mono h e⟩

theorem good_defect : Good (fun c => d/2*c - B c ^ 2) := by
  refine ⟨fun c h e => ?_,fun _ _ h e h' => B_sq_lip h e h'⟩
  have he : B 0 = 0 := by simp [B]
  simpa [he] using B_sq_lip le_rfl h e

namespace Pattern
variable {V : Type} (P : Pattern V)

def Major (R : Finset V) (i : V) : Prop :=
  ∀ F, Good F → 0 ≤ ∑ j ∈ R, P.signed F i j

theorem opposite {i u v : V} (hu : P.s i = P.s u) (hv : P.s i ≠ P.s v)
    (he : P.c i v ≤ P.c u v) {F : ℝ → ℝ} (hF : Good F) :
    0 ≤ P.signed F i u + P.signed F i v := by
  have hs := P.ultra i u v
  rw [min_eq_left he] at hs
  rw [signed,signed,if_pos hu,if_neg hv]
  linarith only [hF.mono _ _ (P.nn i v) hs (P.le i u)]

variable [DecidableEq V]

theorem major (S : Finset V) (hodd : S.card % 2 = 1) : ∃ i ∈ S, P.Major (S.erase i) i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let X := (S ×ˢ S).filter fun p => P.s p.1 ≠ P.s p.2
    by_cases hx : X.Nonempty
    · obtain ⟨⟨u,v⟩,hp,he⟩ := exists_max_image X (fun p => P.c p.1 p.2) hx
      obtain ⟨huv,hd⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      change P.s u ≠ P.s v at hd
      have hne : v ≠ u := fun e => hd (congrArg P.s e.symm)
      have hv' : v ∈ S.erase u := mem_erase.mpr ⟨hne,hv⟩
      let R := (S.erase u).erase v
      have hr : R ⊂ S := (erase_ssubset hv').trans (erase_ssubset hu)
      have ho : R.card % 2 = 1 := by
        unfold R
        rw [card_erase_of_mem hv',card_erase_of_mem hu]
        have hh := card_pos.mpr ⟨v,hv'⟩
        rw [card_erase_of_mem hu] at hh
        omega
      obtain ⟨i,hi,hM⟩ := ih R hr ho
      have hiS := hr.1 hi
      have hiv := (mem_erase.mp hi).1
      have hiu := (mem_erase.mp (mem_erase.mp hi).2).1
      refine ⟨i,hiS,fun F hF => ?_⟩
      have hh : 0 ≤ P.signed F i u + P.signed F i v := by
        by_cases h : P.s i = P.s u
        · have hn : P.s i ≠ P.s v := fun e => hd (h.symm.trans e)
          exact P.opposite h hn (he (i,v) (mem_filter.mpr
            ⟨mem_product.mpr ⟨hiS,hv⟩,hn⟩)) hF
        · have hm : P.s i = P.s v := by
            cases ei : P.s i <;> cases eu : P.s u <;> cases ev : P.s v <;>
              simp_all only [Bool.false_eq_true,Bool.true_eq_false,ne_eq,not_false_eq_true]
          have hk : P.c i u ≤ P.c u v := he (i,u) (mem_filter.mpr
            ⟨mem_product.mpr ⟨hiS,hu⟩,h⟩)
          rw [P.sym u v] at hk
          rw [add_comm]
          exact P.opposite hm h hk hF
      have hq : S.erase i = insert u (insert v (R.erase i)) := by
        unfold R
        rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm hiv,hv'⟩),
          erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm hiu,hu⟩)]
      have hnu : u ∉ insert v (R.erase i) := by simp [R,Ne.symm hne]
      have hnv : v ∉ R.erase i := by simp [R]
      rw [hq,sum_insert hnu,sum_insert hnv]
      linarith only [hh,hM _ hF]
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
      refine ⟨i,hi,fun F hF => sum_nonneg fun j hj => ?_⟩
      have he : P.s i = P.s j := by
        by_contra h
        exact hx ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,(mem_erase.mp hj).2⟩,h⟩⟩
      rw [signed,if_pos he]
      exact hF.nn _ (P.nn _ _) (P.le _ _)

#print axioms major
end Pattern
end SignedEnergy
