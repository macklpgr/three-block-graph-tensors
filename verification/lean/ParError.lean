import ParSquares

/-! # An exact identity with nonnegative remainder for any scalar q -/
open Finset
noncomputable section
namespace SignedEnergy
variable {V : Type} {R S : Finset V} {i : V} {w : V → ℝ}

def err (R : Finset V) (w : V → ℝ) := ∑ j ∈ R, (w j-1)^2

def row (R : Finset V) (f : V → V → ℝ) (i : V) (w : V → ℝ) := ∑ j ∈ R, f i j*w j

theorem err_nn (R : Finset V) (w : V → ℝ) : 0 ≤ err R w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem single_err (hi : i ∈ R) (w : V → ℝ) : (w i-1)^2 ≤ err R w :=
  single_le_sum (fun j _ => sq_nonneg (w j-1)) hi

namespace Pattern
variable (P : Pattern V)

def squares (R : Finset V) (i : V) (w : V → ℝ) (q : ℝ) :=
  ∑ j ∈ R, (d*(w j-1) + w i*(P.M i j-q*P.G i j))^2

def gain (R : Finset V) (i : V) (w : V → ℝ) (q : ℝ) :=
  Q R P.G w + a*(w i*q)^2 + 2*(w i*q)*row R P.G i w

theorem gain_nn (hi : i ∉ R) (w : V → ℝ) (q : ℝ) : 0 ≤ P.gain R i w q := by
  classical
  let v (j : V) := if j=i then w i*q else w j
  have he (j : V) (hj : j ∈ R) : v j = w j := if_neg (fun e : j=i => hi (e ▸ hj))
  have hr : (∑ j ∈ R, P.G i j*v j) = row R P.G i w :=
    sum_congr rfl fun j hj => by rw [he j hj]
  have hz : v i = w i*q := if_pos rfl
  have hp := P.G_psd (insert i R) v
  rwa [Q.insert P.G_sym _ hi,hz,P.G_diag,Q.congr he,hr] at hp

theorem squares_nn (R : Finset V) (i : V) (w : V → ℝ) (q : ℝ) :
    0 ≤ P.squares R i w q := sum_nonneg fun _ _ => sq_nonneg _

theorem squares_expand (R : Finset V) (i : V) (w : V → ℝ) (q : ℝ) :
    P.squares R i w q = d^2*err R w + 2*d*w i*(row R P.M i w - q*row R P.G i w) -
      2*d*w i*(P.S R i - q*P.T R i) + (w i)^2*(P.X R i - 2*q*P.L R i + q^2*P.R₀ R i) := by
  simp only [squares,err,row,Pattern.S,T,X,L,R₀,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq V]

theorem phi_insert (hi : i ∉ R) (w : V → ℝ) :
    P.phi (insert i R) w - a*d = (w i-d)^2 + d*err R w +
      2*w i*row R P.M i w + Q R P.G w + Q R P.H w := by
  have he : row R P.M i w = (∑ j ∈ R, P.G i j*w j) + ∑ j ∈ R, P.H i j*w j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [P.off (fun e : i=j => hi (e.symm ▸ hj)),add_mul]
  rw [phi,he,Q.insert P.G_sym _ hi,Q.insert P.H_sym _ hi,P.G_diag,P.H_diag,sum_insert hi]
  unfold err
  rw [show a=1-d by linarith only [ad]]
  ring

theorem certificate (hi : i ∉ R) (w : V → ℝ) (q : ℝ) :
    d*(P.phi (insert i R) w - a*d) =
      lower (P.S R i) (P.T R i) (P.L R i) (P.R₀ R i) (P.X R i) (w i) q +
      P.squares R i w q + d*P.gain R i w q + d*Q R P.H w := by
  rw [P.phi_insert hi,P.squares_expand,gain,lower]
  ring

theorem phi_floor (S : Finset V) (hw : ∀ i ∈ S, 0 ≤ w i) :
    d*err S w ≤ P.phi S w := by
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (P.G_psd S w)) (P.H_Q hw)

theorem phi_nn (S : Finset V) (hw : ∀ i ∈ S, 0 ≤ w i) : 0 ≤ P.phi S w :=
  (mul_nonneg d_pos.le (err_nn _ _)).trans (P.phi_floor S hw)

theorem close (hw : ∀ i ∈ S, 0 ≤ w i) (h : P.phi S w ≤ a*d) : err S w ≤ a := by
  apply le_of_mul_le_mul_left _ d_pos
  exact (P.phi_floor S hw).trans (h.trans_eq (mul_comm _ _))

theorem positive (hw : ∀ i ∈ S, 0 ≤ w i) (h : P.phi S w ≤ a*d) (hi : i ∈ S) :
    0 < w i ∧ w i < 2 := by
  have he := (single_err hi w).trans (P.close hw h)
  constructor <;> nlinarith only [he,a_lt]

theorem short (hi : i ∉ R) (hw : ∀ j ∈ insert i R, 0 ≤ w j)
    (h : P.phi (insert i R) w ≤ a*d) : 2*P.D R i < d^2 := by
  have hx := hw i (mem_insert_self _ _)
  have hr (j : V) (hj : j ∈ R) : 0 ≤ w j := hw _ (mem_insert_of_mem hj)
  let y := 1-Real.sqrt (err R w)
  have he := P.close hw h
  rw [err,sum_insert hi] at he
  have hu : err R w ≤ 1 := by
    unfold err
    linarith only [he,sq_nonneg (w i-1),a_lt]
  have hy : 0 ≤ y := sub_nonneg.mpr (Real.sqrt_le_one.mpr hu)
  have hsq : (y-1)^2 = err R w := by
    unfold y
    linarith only [Real.sq_sqrt (err_nn R w)]
  have hl (j : V) (hj : j ∈ R) : y ≤ w j := by
    unfold y
    linarith only [Real.neg_sqrt_le_of_sq_le (single_err hj w)]
  have hb : y*P.D R i ≤ ∑ j ∈ R, P.H i j*w j := by
    rw [mul_comm,D,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hl j hj) (P.H_nn i j)
  apply short_slack hx hy
  rw [hsq,err]
  have hn := P.G_psd (insert i R) w
  have hh := P.H_Q hr
  rw [phi,Q.insert P.H_sym _ hi,P.H_diag,sum_insert hi] at h
  linarith only [h,hn,hh,mul_le_mul_of_nonneg_left hb hx]

#print axioms certificate
#print axioms short
end Pattern
end SignedEnergy
