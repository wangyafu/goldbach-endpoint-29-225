import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The alternating positive-part residuals in the seven-stage comparison. -/

namespace GoldbachT12.T12

noncomputable section

variable {α : Type*}

def primeIndicator (prime : α → Prop) (x : α) : ℝ := by
  classical
  exact if prime x then 1 else 0

def residual (P : α → ℝ) (D : ℕ → α → ℝ) (x : α) : ℕ → ℝ
  | 0 => P x
  | 1 => max (D 1 x - P x) 0
  | n+2 => max (residual P D x n - D (n+2) x) 0

theorem residual_nonneg (P : α → ℝ) (D : ℕ → α → ℝ) {x : α} (hP : 0 ≤ P x) (j : ℕ) :
    0 ≤ residual P D x j := by
  cases j with
  | zero => exact hP
  | succ j => cases j <;> exact le_max_right _ _

/-- `partialKernel k` includes the initial term and the next `k` subtractions. -/
def partialKernel (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α) : ℕ → ℝ
  | 0 => D 1 x * P y
  | k+1 => partialKernel P D x y k -
      if k % 2 = 0 then residual P D x (k+1) * D (k+2) y
      else D (k+2) x * residual P D y (k+1)

def uncorrectedKernel (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α) : ℝ := partialKernel P D x y 6

private theorem subtract_right_le {F a b c : ℝ} (h : F ≤ a*b) (ha : 0 ≤ a) :
    F - a*c ≤ a*max (b-c) 0 := by
  calc
    _ ≤ a*b-a*c := sub_le_sub_right h _
    _ = a*(b-c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha

private theorem subtract_left_le {F a b c : ℝ} (h : F ≤ a*b) (hb : 0 ≤ b) :
    F - c*b ≤ max (a-c) 0*b := by
  calc
    _ ≤ a*b-c*b := sub_le_sub_right h _
    _ = (a-c)*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb

theorem initial_bound (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α) (hy : 0 ≤ P y) :
    partialKernel P D x y 0 ≤ P x * P y + residual P D x 1 * P y := by
  have hx : D 1 x - P x ≤ residual P D x 1 := le_max_left _ _
  simpa only [partialKernel, sub_mul, sub_le_iff_le_add, add_comm] using mul_le_mul_of_nonneg_right hx hy

theorem uncorrectedKernel_le (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α)
    (hx : 0 ≤ P x) (hy : 0 ≤ P y) (hxy : P x*P y = 0) :
    uncorrectedKernel P D x y ≤ residual P D x 7 * residual P D y 6 := by
  let R := residual P D
  let F := partialKernel P D x y
  have h₁ : F 0 ≤ R x 1 * R y 0 := by
    have h := initial_bound P D x y hy
    rwa [hxy, zero_add] at h
  have h₂ : F 1 ≤ R x 1 * R y 2 := subtract_right_le h₁ (residual_nonneg P D hx 1)
  have h₃ : F 2 ≤ R x 3 * R y 2 := subtract_left_le h₂ (residual_nonneg P D hy 2)
  have h₄ : F 3 ≤ R x 3 * R y 4 := subtract_right_le h₃ (residual_nonneg P D hx 3)
  have h₅ : F 4 ≤ R x 5 * R y 4 := subtract_left_le h₄ (residual_nonneg P D hy 4)
  have h₆ : F 5 ≤ R x 5 * R y 6 := subtract_right_le h₅ (residual_nonneg P D hx 5)
  exact subtract_left_le h₆ (residual_nonneg P D hy 6)

theorem primeIndicator_nonneg (prime : α → Prop) (x : α) : 0 ≤ primeIndicator prime x := by
  unfold primeIndicator
  split <;> norm_num

theorem uncorrectedKernel_nonprime_le (prime : α → Prop) (D : ℕ → α → ℝ) {x y : α}
    (hxy : ¬ (prime x ∧ prime y)) :
    uncorrectedKernel (primeIndicator prime) D x y ≤
      residual (primeIndicator prime) D x 7 * residual (primeIndicator prime) D y 6 := by
  refine uncorrectedKernel_le _ _ _ _ (primeIndicator_nonneg _ _) (primeIndicator_nonneg _ _) ?_
  classical
  by_cases hx : prime x <;> by_cases hy : prime y <;> simp_all [primeIndicator]

#print axioms initial_bound
#print axioms uncorrectedKernel_le
#print axioms uncorrectedKernel_nonprime_le

end
end GoldbachT12.T12
