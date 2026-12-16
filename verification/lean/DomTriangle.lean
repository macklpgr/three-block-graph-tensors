import DomUpper

/-! # A three-site family attaining the scalar profile -/
noncomputable section
namespace Dominant

inductive Site where
  | left
  | right
  | tip
  deriving DecidableEq

namespace Site
def base (c : Bool) := if c then right else left

def table (t : ℝ) : Site → Site → ℝ
  | left, right | right, left => 1-t^2
  | left, tip | tip, left | right, tip | tip, right => (1+t)/2
  | _, _ => 0

def x (t : ℝ) : Site → ℝ
  | tip => 1
  | _ => -t

def y : Site → ℝ
  | tip => 0
  | left => -1
  | right => 1

variable {t : ℝ}

theorem diag (t : ℝ) (i : Site) : table t i i = 0 := by cases i <;> rfl

theorem sym (t : ℝ) (i j : Site) : table t i j = table t j i := by
  cases i <;> cases j <;> rfl

theorem gram (t : ℝ) (i j : Site) : 2*table t i j = 1-x t i*x t j-(1-t^2)*y i*y j := by
  cases i <;> cases j <;> simp [table,x,y] <;> ring

theorem norm (t : ℝ) (i : Site) : (x t i)^2+(1-t^2)*(y i)^2 = 1 := by
  cases i <;> simp [x,y]

set_option maxHeartbeats 800000 in
theorem mass_identity (t : ℝ) (a b i j : Site) (p q z h : ℝ) :
    4*(p*q*table t a b + p*z*table t a i + p*h*table t a j + q*z*table t b i +
      q*h*table t b j + z*h*table t i j) =
    (p+q+z+h)^2 - (p*x t a + q*x t b + z*x t i + h*x t j)^2 -
      (1-t^2)*(p*y a + q*y b + z*y i + h*y j)^2 := by
  have he (u v : Site) (l r : ℝ) := congrArg (fun c => l*r*c) (gram t u v)
  have hd (u : Site) (l : ℝ) := congrArg (fun c => l^2*c) (norm t u)
  linarith only [he a b p q,he a i p z,he a j p h,he b i q z,he b j q h,he i j z h,
    hd a p,hd b q,hd i z,hd j h]

theorem repetition (a b i j : Site) :
    a=b ∨ i=j ∨ a=i ∨ a=j ∨ b=i ∨ b=j := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem four (ht : 0 ≤ t) (hu : t ≤ 1/2) : Four (table t) := by
  have hp : 0 ≤ (1+t)/2 := by positivity
  have hd : (1+t)/2 ≤ 1-t^2 := by nlinarith only [ht,hu]
  have hn (i j : Site) : 0 ≤ table t i j := by
    cases i <;> cases j <;> simp only [table] <;> linarith only [hp,hd]
  have hl {i j : Site} (he : i ≠ j) : (1+t)/2 ≤ table t i j := by
    cases i <;> cases j <;> simp_all only [table,ne_eq,not_true_eq_false] <;> exact le_rfl
  have hh (i j : Site) : table t i j ≤ 1-t^2 := by
    cases i <;> cases j <;> simp only [table] <;> linarith only [hp,hd]
  refine ⟨diag t,sym t,hn,?_,?_,?_⟩
  · intro i j k
    by_cases e : i=j
    · subst j; simp [diag]
    by_cases e' : j=k
    · subst k; simp [diag]
    linarith only [hl e,hl e',hh i k,sq_nonneg t,ht]
  · intro a b i j
    rcases repetition a b i j with e|e|e|e|e|e
    · subst b
      rw [diag,zero_mul]
      exact add_nonneg (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))
    · subst j
      rw [diag,mul_zero]
      exact add_nonneg (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))
    · subst i; rw [diag,sym t b a]; simp [mul_comm]
    · subst j; rw [diag,sym t b a,sym t i a]; simp [mul_comm]
    · subst i; simp [diag]
    · subst j; rw [diag,sym t i b]; simp
  · intro a b i j p q z h _ _ _ _ he
    rw [mass_identity,he,one_pow]
    exact sub_le_self _ (mul_nonneg (hp.trans hd) (sq_nonneg _)) |>.trans
      (sub_le_self _ (sq_nonneg _))

theorem four_pull {V : Type} (c : V → Site) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    Four (fun i j => table t (c i) (c j)) := by
  have h := four ht hu
  exact ⟨fun _ => h.diag _, fun _ _ => h.sym _ _,fun _ _ => h.nn _ _,
    fun _ _ _ => h.triangle _ _ _,fun _ _ _ _ => h.ptolemy _ _ _ _,
    fun _ _ _ _ => h.mass _ _ _ _⟩

#print axioms mass_identity
#print axioms four_pull
end Site
end Dominant
