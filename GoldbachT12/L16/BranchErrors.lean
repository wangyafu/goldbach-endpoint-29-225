import GoldbachT12.L16.Branch
import GoldbachT12.L16.SquarefreeError
import GoldbachT12.L16.StoppingBudgets

/-! Final logarithmic estimates for the two finite Fourier errors of a branch. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.L16.RoughPrimeBranch

noncomputable section

variable {d b : ℕ} (r : RoughPrimeBranch d b)

def originalWeight (Z : ℝ) (n : ℕ) : ℂ :=
  if Squarefree n then roughPart Z b r.slot (r.coefficient Z) n else 0

def truncationError (z Z : ℝ) (K n : ℕ) : ℂ :=
  freePart z K b r.slot (r.coefficient Z) n - roughPart z b r.slot (r.coefficient Z) n

def squarefreeError (Z : ℝ) (n : ℕ) : ℂ :=
  if Squarefree n then 0 else roughPart Z b r.slot (r.coefficient Z) n

theorem roughPart_norm_le (Z : ℝ) (n : ℕ) :
    ‖roughPart Z b r.slot (r.coefficient Z) n‖ ≤ ‖r.scale‖ * (n.divisors.card : ℝ)^d := by
  have hw (v : Fin d → ℕ) : ‖∏ i ∈ Finset.range b, (roughIndicator Z (v (r.slot i)) : ℂ)‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    unfold roughIndicator
    split <;> simp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ factorLabels d n, ‖r.scale‖ := Finset.sum_le_sum fun v _ ↦ by
      rw [norm_mul, ← mul_one ‖r.scale‖]
      exact mul_le_mul (r.coefficient_norm_le Z n v) (hw v) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((factorLabels d n).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast factorLabels_card_le d n) (norm_nonneg _)

theorem original_fourier_mass (X : ℕ) (Z t : ℝ) (hX : 0 < X) (ht : 0 < t)
    (hZ : (2*(X:ℝ))^t ≤ Z) :
    (∫ α : Torus, ‖finiteTransform X (r.originalWeight Z) α‖^2 ∂haar) ≤
      (X : ℝ) * (‖r.scale‖ * ((2 : ℝ)^⌊t⁻¹⌋₊)^d)^2 := by
  simp only [finiteTransform, integral_sq_finite_fourier]
  have hpt (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) :
      ‖r.originalWeight Z n‖ ≤ ‖r.scale‖ * ((2 : ℝ)^⌊t⁻¹⌋₊)^d := by
    unfold originalWeight
    split
    · rename_i hs
      by_cases hz : roughPart Z b r.slot (r.coefficient Z) n = 0
      · rw [hz, norm_zero]; positivity
      · have hh := rough_squarefree_divisor_bound hX (Finset.mem_Ioc.mp hn).2 ht hZ
          (r.roughPart_support (Finset.mem_Ioc.mp hn).1 Z hz) hs
        exact (r.roughPart_norm_le Z n).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hh) _) (norm_nonneg _))
    · simp only [norm_zero]; positivity
  trans ∑ _n ∈ Finset.Ioc 0 X, (‖r.scale‖ * ((2 : ℝ)^⌊t⁻¹⌋₊)^d)^2
  · exact Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt n hn) _
  · simp [nsmul_eq_mul]

theorem truncation_fourier_moment (X K : ℕ) (hX : 0 < X) (z Z : ℝ) :
    (∫ α : Torus, ‖finiteTransform X (r.truncationError z Z K) α‖^2 ∂haar) ≤
      (‖r.scale‖ * ((2:ℝ)^b-1))^2 *
        Real.sqrt ((X : ℝ) * (1 + Real.log X)^(2^(4*d)-1)) *
        Real.sqrt (∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z K n : ℝ)^(4*b)) := by
  unfold finiteTransform truncationError freePart roughPart
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact sieve_fourier_L2_error X K b d hX (norm_nonneg _) (factorLabels d) (fun _ v j ↦ v (r.slot j))
    (r.coefficient Z) (factorLabels_card_le d) (fun n v _ ↦ r.coefficient_norm_le Z n v)
    (fun _ _ hv j _ ↦ factorLabels_dvd hv (r.slot j))

theorem squarefree_fourier_moment (X Z : ℕ) (hZ : 2 ≤ Z) (A : ℝ)
    (hA : ∀ n ∈ Finset.Ioc 0 X, ‖r.scale‖ * (n.divisors.card : ℝ)^d ≤ A) :
    (∫ α : Torus, ‖finiteTransform X (r.squarefreeError Z) α‖^2 ∂haar) ≤
      (X : ℝ) / ((Z : ℝ)-1) * A^2 :=
  dropping_squarefree_fourier_error X Z hZ _ (fun n hn ↦ (r.roughPart_norm_le Z n).trans (hA n hn))
    (fun _ hn ↦ r.roughPart_support (Finset.mem_Ioc.mp hn).1 Z)

theorem integral_sq_finiteTransform_add_le (X : ℕ) (f g : ℕ → ℂ) :
    (∫ α : Torus, ‖finiteTransform X (fun n ↦ f n + g n) α‖^2 ∂haar) ≤
      2 * ((∫ α : Torus, ‖finiteTransform X f α‖^2 ∂haar) + (∫ α : Torus, ‖finiteTransform X g α‖^2 ∂haar)) := by
  simp only [finiteTransform, integral_sq_finite_fourier, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)])

#print axioms original_fourier_mass
#print axioms truncation_fourier_moment
#print axioms squarefree_fourier_moment
#print axioms integral_sq_finiteTransform_add_le

end
end GoldbachT12.L16.RoughPrimeBranch
