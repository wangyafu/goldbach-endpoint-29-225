import GoldbachT12.L15.FejerKernel

/-! Expanding the positive complete row while keeping its second variable on the short side. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem continuous_probability_fourier (p : ProbabilityWeight) : Continuous p.fourier := by
  unfold ProbabilityWeight.fourier fourierSum
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_phase n)

theorem continuous_fejerKernel (H : ℕ) : Continuous (fejerKernel H) := by
  unfold fejerKernel dirichletPrefix
  exact ((continuous_finsetSum (Finset.range H) fun n _ ↦ continuous_phase (n : ℤ)).norm.pow 2).div_const
    (H : ℝ)

def rowFrequencies (H : ℕ) : Finset ℤ := Finset.Ioo (-(H : ℤ)) H

def probabilityFejer (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) : ℝ :=
  ∫ γ : Torus, ‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) ∂haar

theorem probabilityFejer_nonneg (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) :
    0 ≤ probabilityFejer p H n n' α :=
  integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (fejerKernel_nonneg _ _))

theorem probabilityFejer_expansion (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) :
    (probabilityFejer p H n n' α : ℂ) = ∑ j ∈ rowFrequencies H,
      ((fejerCoeff H j * correlation p (j * n') : ℝ) : ℂ) * phase (j * n) α := by
  let c (j : ℤ) : ℂ := (fejerCoeff H j : ℂ) * phase (j * n) α
  let f (j : ℤ) (γ : Torus) : ℂ := (↑(‖p.fourier γ‖^2) : ℂ) * phase (-(j * n')) γ
  have hfi (j : ℤ) : Integrable (fun γ ↦ c j * f j γ) haar := by
    have hcont : Continuous (f j) :=
      (Complex.continuous_ofReal.comp ((continuous_probability_fourier p).norm.pow 2)).mul
        (continuous_phase (-(j * n')))
    exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ γ : Torus, ((‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) : ℝ) : ℂ) ∂haar :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = ∫ γ : Torus, ∑ j ∈ rowFrequencies H, c j * f j γ ∂haar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
      change ((‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, fejer_expansion, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, f]
      rw [phase_sub_arg, ← phase_mul j n α, ← phase_mul j n' γ, ← phase_neg]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ ↦ hfi j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, show (∫ γ, f j γ ∂haar) = (correlation p (j * n') : ℂ) from
        integral_probability_character p (j * n'), Complex.ofReal_mul]
      dsimp only [c]
      ring

/-- L15's Fejér row: a complete first short interval and a restricted second short side. -/
def primeRow (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) : ℝ :=
  ∑ n' ∈ short, ∑ r ∈ Finset.range N, probabilityFejer p (2 * M) (N + r : ℕ) n' α

theorem primeRow_nonneg (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) :
    0 ≤ primeRow p M N short α :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ probabilityFejer_nonneg ..

theorem primeRow_expansion (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) :
    (primeRow p M N short α : ℂ) = ∑ n' ∈ short, ∑ j ∈ rowFrequencies (2 * M),
      ((fejerCoeff (2 * M) j * correlation p (j * n') : ℝ) : ℂ) * dirichletBlock N (j • α) := by
  simp only [primeRow, Complex.ofReal_sum, probabilityFejer_expansion]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dirichletBlock, Finset.mul_sum, ← phase_mul, mul_comm j]

theorem primeRow_upper (p : ProbabilityWeight) {M : ℕ} (hM : 0 < M) (N : ℕ)
    (short : Finset ℕ) (α : Torus) :
    primeRow p M N short α ≤ (N : ℝ) * short.card * p.squareMass +
      ∑ n' ∈ short, ∑ j ∈ (rowFrequencies (2 * M)).erase 0,
        correlation p (j * n') * ‖dirichletBlock N (j • α)‖ := by
  classical
  let J := rowFrequencies (2 * M)
  have hj : (0 : ℤ) ∈ J := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hM' : 0 < 2 * M := by omega
  have hrow : ‖(primeRow p M N short α : ℂ)‖ = primeRow p M N short α :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (primeRow_nonneg ..))
  rw [← hrow, primeRow_expansion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n' ∈ short, (∑ j ∈ J,
        (fejerCoeff (2 * M) j * correlation p (j * n')) * ‖dirichletBlock N (j • α)‖) := by
      refine Finset.sum_le_sum fun n' _ ↦ (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (fejerCoeff_nonneg _ _)
        (correlation_nonneg _ _))]
    _ ≤ ∑ n' ∈ short, ((∑ j ∈ J.erase 0,
        correlation p (j * n') * ‖dirichletBlock N (j • α)‖) + (N : ℝ) * p.squareMass) := by
      refine Finset.sum_le_sum fun n' _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ hj]
      have hzero : ‖dirichletBlock N (0 : Torus)‖ = N := by
        simp [dirichletBlock, phase, Finset.sum_const, nsmul_eq_mul]
      simp only [zero_mul, zero_zsmul, fejerCoeff_zero hM', correlation_zero, one_mul, hzero,
        mul_comm p.squareMass]
      refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (correlation_nonneg _ _) (fejerCoeff_le_one hM' j)) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

#print axioms probabilityFejer_expansion
#print axioms primeRow_expansion
#print axioms primeRow_upper

end
end L15
end GoldbachT12
