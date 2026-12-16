import DomMetric

/-! # A quantitative transfer of mass from the nearer endpoint -/
open Finset
noncomputable section
namespace Dominant
namespace Frame
variable {V : Type} {d : V → V → ℝ} {A : Frame d} {R : ℝ}

def Slack (A : Frame d) (R : ℝ) := ∃ k, A.u k + R = cap A.t ∧ ∀ i, A.u i ≤ A.u k

theorem slack_exists [Fintype V] (A : Frame d) : ∃ R, A.Slack R := by
  obtain ⟨k,_,he⟩ := exists_max_image univ A.u ⟨A.a,mem_univ _⟩
  exact ⟨cap A.t - A.u k,k,by ring,fun i => he i (mem_univ _)⟩

theorem Slack.nn (h : A.Slack R) : 0 ≤ R := by
  obtain ⟨k,hk,_⟩ := h
  linarith only [hk,A.u_cap k]

theorem Slack.cap (h : A.Slack R) : R ≤ Dominant.cap A.t := by
  obtain ⟨k,hk,_⟩ := h
  linarith only [hk,A.u_nn k]

theorem Slack.le (h : A.Slack R) : R ≤ A.t := h.cap.trans A.cap_le

theorem Slack.bound (h : A.Slack R) (i : V) : A.u i ≤ Dominant.cap A.t - R := by
  obtain ⟨k,hk,he⟩ := h
  linarith only [hk,he i]

theorem orientation (A : Frame d) (i : V) : ∃ a b, d a b = A.D ∧ d a i = A.D*A.r i + A.u i ∧
    ∀ k, d a k + d b k = A.D + 2*A.u k := by
  rcases le_total (d A.a i) (d A.b i) with e|e
  · exact ⟨A.a,A.b,A.pair,(min_eq_left e).symm.trans (A.near i),A.both⟩
  · exact ⟨A.b,A.a,(A.ok.sym _ _).trans A.pair,(min_eq_right e).symm.trans (A.near i),
      fun k => (add_comm _ _).trans (A.both k)⟩

theorem transfer_raw {i k : V} (hk : A.u k + R = cap A.t) {p z l : ℝ}
    (hp : 0 ≤ p) (hz : 0 ≤ z) (hl : 0 ≤ l) (hle : l ≤ p) (he : p+p+z = 1) :
    4*(p*p*A.D + p*z*(A.D + 2*(cap A.t - R))) +
      4*l*((2*p-z-l)*A.u i - (l+z)*A.D*A.r i) ≤ 1 := by
  obtain ⟨a,b,hp',hi,hb⟩ := A.orientation i
  have hm := A.ok.mass a b k i (p-l) p z l (sub_nonneg.mpr hle) hp hz hl
    (by linarith only [he])
  have ht := A.ok.triangle a i k
  rw [A.ok.sym i k] at ht
  rw [hp'] at hm
  have he₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg hz hl)
  have he₂ := congrArg (fun x => p*l*x) (hb i)
  have he₃ := congrArg (fun x => p*z*x) (hb k)
  have he₄ := congrArg (fun x => (l+z)*l*x) hi
  have he₅ := congrArg (fun x => p*z*x) hk
  linarith only [hm,he₁,he₂,he₃,he₄,he₅]

theorem Slack.transfer (h : A.Slack R) (i : V) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    l*(A.u i - 2*(A.t+l)*A.r i) ≤ 2*A.t*R := by
  let p := 1/(2*(1+A.t))
  let z := A.t/(1+A.t)
  have ht := A.tn
  have hp : 0 ≤ p := by unfold p; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hn : 0 < 1+A.t := by positivity
  have he : p+p+z = 1 := by unfold p z; field_simp; ring
  have hzt : z ≤ A.t := (div_le_iff₀ hn).mpr (by linarith only [sq_nonneg A.t])
  have hlow : 1/2 ≤ 2*p-z-l := by linarith only [he,hzt,hu,A.small]
  have hle : l ≤ p := by linarith only [he,hzt,hu,A.small]
  have hmass : 4*(p*p*A.D + p*z*(A.D + 2*(Dominant.cap A.t - R))) =
      1 - 4*z*(1-z)*R := by
    rw [A.param]
    unfold p z Dominant.cap
    field_simp
    ring
  have hs : z*(1-z)*R ≤ A.t*R := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hz (sub_le_self _ hz)).trans hzt) h.nn
  obtain ⟨k,hk,_⟩ := h
  have hr := transfer_raw (i:=i) hk hp hz hl hle he
  rw [hmass] at hr
  have hu' := mul_le_mul_of_nonneg_right hlow (A.u_nn i)
  have hd : (l+z)*A.D ≤ A.t+l :=
    (mul_le_of_le_one_right (add_nonneg hl hz) A.le_one).trans (by linarith only [hzt])
  have hu'' := mul_le_mul_of_nonneg_right hd (A.r_box i).1
  linarith only [hr,hs,mul_le_mul_of_nonneg_left hu' hl,mul_le_mul_of_nonneg_left hu'' hl]

theorem Slack.nontied (h : A.Slack R) (i : V) {l : ℝ} (hl : 0 < l) (ht : A.t ≤ l)
    (hu : l ≤ 1/4096) : A.u i ≤ 8*l*A.v i + 4*A.t*R/l := by
  have he := h.transfer i hl.le (hu.trans (by norm_num))
  have hd : 16*l ≤ A.D := by linarith only [hu,A.large]
  have hh := mul_le_mul_of_nonneg_right hd (A.s_nn i)
  rw [A.Ds] at hh
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add,mul_div_cancel₀ _ hl.ne']
  linarith only [he,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (A.r_box i).1) hl.le,
    mul_le_mul_of_nonneg_left (A.change i) (sq_nonneg l),
    mul_le_mul_of_nonneg_left hh hl.le]

def trim (A : Frame d) (R : ℝ) (i : V) := max 0 (A.u i - 16*A.t*R)

def upper (A : Frame d) (R : ℝ) := cap A.t - R/2

theorem Slack.upper_le (h : A.Slack R) : A.t/4 ≤ A.upper R := by
  have hh := h.cap
  unfold upper
  unfold Dominant.cap at hh ⊢
  linarith only [hh,sq_nonneg A.t]

theorem Slack.trim_nn (_h : A.Slack R) (i : V) : 0 ≤ A.trim R i := le_max_left _ _

theorem Slack.trim_le (h : A.Slack R) (i : V) : A.trim R i ≤ A.u i :=
  max_le (A.u_nn i) (sub_le_self _ (mul_nonneg (by linarith only [A.tn]) h.nn))

theorem Slack.trim_box (h : A.Slack R) (i : V) :
    0 ≤ A.trim R i ∧ A.trim R i ≤ A.upper R := by
  exact ⟨h.trim_nn i,(h.trim_le i).trans ((h.bound i).trans
    (by unfold upper; linarith only [h.nn]))⟩

theorem trim_loss (A : Frame d) (R : ℝ) (i : V) :
    A.u i - A.trim R i ≤ 16*A.t*R := sub_le_comm.mpr (le_max_right _ _)

theorem Slack.optimized (h : A.Slack R) (i : V) :
    A.trim R i ≤ 2*A.t*A.r i + 4*Real.sqrt (A.t*R*A.r i) := by
  let a := A.u i - 2*A.t*A.r i
  have ht := A.tn
  have hR := h.nn
  have hr := (A.r_box i).1
  have hh := Real.sqrt_nonneg (A.t*R*A.r i)
  rcases le_or_gt a (16*A.t*R) with ha|ha
  · exact max_le (by positivity) (by unfold a at ha; linarith only [ha,hh])
  have hap : 0 < a := lt_of_le_of_lt (by positivity) ha
  have har : a ≤ A.r i := by
    have he := h.transfer i (by norm_num : (0:ℝ) ≤ 1/4) le_rfl
    unfold a at ha ⊢
    linarith only [he,ha]
  have hp := hap.trans_le har
  have he := h.transfer i (l:=a/(4*A.r i)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [har]))
  field_simp at he
  have hs : a^2 ≤ 16*(A.t*R*A.r i) := by
    unfold a at he ⊢
    linarith only [he]
  have hk := Real.sq_sqrt (mul_nonneg (mul_nonneg ht hR) hr)
  have hb : a ≤ 4*Real.sqrt (A.t*R*A.r i) := by nlinarith only [hs,hk,hh]
  unfold a at hb
  linarith only [hb,h.trim_le i]

#print axioms Slack.transfer
#print axioms Slack.nontied
#print axioms Slack.optimized
end Frame
end Dominant
