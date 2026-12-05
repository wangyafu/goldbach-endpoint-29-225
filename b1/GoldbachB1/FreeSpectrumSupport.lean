import GoldbachT12.L15.L2
import GoldbachT12.L16.Decomposition

/-! A coefficient supported near the freezing walls is small on the whole circle. -/

open Finset MeasureTheory

namespace GoldbachT12.B1

open L15 L16

theorem squareIntegral_finiteTransform_le_support {N : ℕ} (w : ℕ → ℂ) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 N) (hzero : ∀ n ∈ Ioc 0 N, n ∉ S → w n = 0)
    {A : ℝ} (hnorm : ∀ n ∈ S, ‖w n‖ ≤ A) :
    squareIntegral Set.univ (finiteTransform N w) ≤ (S.card : ℝ) * A ^ 2 := by
  unfold squareIntegral finiteTransform
  rw [Measure.restrict_univ, integral_sq_finite_fourier]
  rw [← sum_subset hS (fun n hn ho ↦ by rw [hzero n hn ho, norm_zero, zero_pow (by decide)])]
  calc
    _ ≤ ∑ _n ∈ S, A ^ 2 := sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hnorm n hn) 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

#print axioms squareIntegral_finiteTransform_le_support

end GoldbachT12.B1
