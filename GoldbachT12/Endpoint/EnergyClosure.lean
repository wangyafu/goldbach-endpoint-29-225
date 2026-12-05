import GoldbachT12.Endpoint.TupleSpectrum
import GoldbachT12.L15.L2

/-! Summing negative coefficient discrepancies forces a lower bound on tuple energy. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12.Endpoint

noncomputable section

def coefficientGap {ι : Type*} (I : Finset ι) (F W : ι → Torus → ℂ) (n : ℤ) : ℝ :=
  ∑ j ∈ I, ∫ α : Torus, (F j α * W j α * phase (-n) α).re ∂haar

theorem setFourier_norm_le (A : Finset ℤ) (α : Torus) : ‖setFourier A α‖ ≤ A.card := by
  simpa only [setFourier, norm_phase, Finset.sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le A (fun n ↦ phase n α)

theorem continuous_setFourier (A : Finset ℤ) : Continuous (setFourier A) :=
  continuous_finsetSum _ (fun n _ ↦ L15.continuous_phase n)

theorem measurableSet_setSpectrum (A : Finset ℤ) (η : ℝ) : MeasurableSet (setSpectrum A η) :=
  measurableSet_le measurable_const (continuous_setFourier A).norm.measurable

private theorem integrable_test {F W : Torus → ℂ} (hF : MemLp F 2 haar) (hW : MemLp W 2 haar)
    {ψ : Torus → ℂ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ α, ‖ψ α‖ ≤ C) :
    Integrable (fun α ↦ (F α * W α * ψ α).re) haar := by
  refine ((L15.mixed_integrable hF hW).const_mul C).mono' ?_ ?_
  · have h := ((hF.aestronglyMeasurable.mul hW.aestronglyMeasurable).mul hψ.aestronglyMeasurable)
    exact Complex.continuous_re.comp_aestronglyMeasurable h
  · apply Filter.Eventually.of_forall
    intro α
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC α) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem gap_sum_eq_integral {ι : Type*} (I : Finset ι) (F W : ι → Torus → ℂ)
    (hF : ∀ j ∈ I, MemLp (F j) 2 haar) (hW : ∀ j ∈ I, MemLp (W j) 2 haar) (A : Finset ℤ) :
    ∑ n ∈ A, coefficientGap I F W n =
      ∑ j ∈ I, ∫ α : Torus, (F j α * W j α * conj (setFourier A α)).re ∂haar := by
  unfold coefficientGap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← integral_finsetSum _ (fun n _ ↦ integrable_test (hF j hj) (hW j hj) (L15.continuous_phase (-n))
    (fun α ↦ (norm_phase (-n) α).le))]
  congr 1
  funext α
  change _ = (F j α * W j α * (starRingEnd ℂ) (∑ n ∈ A, phase n α)).re
  rw [map_sum, Finset.mul_sum]
  simp only [← L15.phase_neg]
  exact (map_sum Complex.reCLM.toAddMonoidHom (fun n ↦ F j α * W j α * phase (-n) α) A).symm

theorem test_integral_lower {F W : Torus → ℂ} (hF : MemLp F 2 haar) (hW : MemLp W 2 haar)
    (A : Finset ℤ) {η : ℝ} (hη : 0 ≤ η) :
    - (∫ α : Torus, (F α * W α * conj (setFourier A α)).re ∂haar) ≤
      (A.card:ℝ) * (L15.mixedIntegral (setSpectrum A η) F W + η * L15.mixedIntegral Set.univ F W) := by
  let U := setSpectrum A η
  have hU : MeasurableSet U := measurableSet_setSpectrum _ _
  let g (α : Torus) := (F α * W α * conj (setFourier A α)).re
  have hg : Integrable g haar := integrable_test hF hW (Complex.continuous_conj.comp (continuous_setFourier A))
    (fun α ↦ by simpa using setFourier_norm_le A α)
  have hmix := L15.mixed_integrable hF hW
  have hpt (α : Torus) : -g α ≤ ‖F α‖ * ‖W α‖ * ‖setFourier A α‖ := by
    refine (neg_le_abs _).trans ?_
    simpa only [g, norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (F α * W α * conj (setFourier A α))
  have hhigh : -(∫ α in U, g α ∂haar) ≤ (A.card:ℝ) * L15.mixedIntegral U F W := by
    rw [← integral_neg, L15.mixedIntegral, ← integral_const_mul]
    refine setIntegral_mono_on hg.neg.integrableOn (hmix.const_mul _).integrableOn hU fun α _ ↦ ?_
    refine (hpt α).trans ?_
    rw [mul_comm (A.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (setFourier_norm_le A α) (by positivity)
  have hlow : -(∫ α in Uᶜ, g α ∂haar) ≤ η * (A.card:ℝ) * L15.mixedIntegral Set.univ F W := by
    rw [← integral_neg]
    calc
      _ ≤ ∫ α in Uᶜ, (η*(A.card:ℝ))* (‖F α‖ * ‖W α‖) ∂haar := by
        refine setIntegral_mono_on hg.neg.integrableOn (hmix.const_mul _).integrableOn hU.compl fun α hα ↦ ?_
        have h : ‖setFourier A α‖ ≤ η * (A.card:ℝ) := le_of_lt (lt_of_not_ge hα)
        exact (hpt α).trans (by rw [mul_comm (η*(A.card:ℝ))]; exact mul_le_mul_of_nonneg_left h (by positivity))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hmix.integrableOn
          (Filter.Eventually.of_forall (fun _ ↦ by positivity)) (Set.subset_univ _).eventuallyLE) (by positivity)
  change -(∫ α, g α ∂haar) ≤ _
  rw [← integral_add_compl hU hg, neg_add]
  exact (add_le_add hhigh hlow).trans_eq (by ring)

theorem discrepancy_forces_spectral_mass {ι : Type*} (I : Finset ι) (F W : ι → Torus → ℂ)
    (hF : ∀ j ∈ I, MemLp (F j) 2 haar) (hW : ∀ j ∈ I, MemLp (W j) 2 haar)
    (A : Finset ℤ) (hA : A.Nonempty) {η H : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ n ∈ A, coefficientGap I F W n ≤ -H) :
    H ≤ (∑ j ∈ I, L15.mixedIntegral (setSpectrum A η) (F j) (W j)) +
      η * ∑ j ∈ I, L15.mixedIntegral Set.univ (F j) (W j) := by
  have hcard : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hsum := Finset.sum_le_sum hgap
  rw [gap_sum_eq_integral I F W hF hW A, Finset.sum_const, nsmul_eq_mul, mul_neg] at hsum
  have ht := Finset.sum_le_sum (fun j hj ↦ test_integral_lower (hF j hj) (hW j hj) A hη)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  exact le_of_mul_le_mul_left ((show (A.card:ℝ)*H ≤ _ by linarith only [hsum]).trans ht) hcard

theorem energy_of_comparison {ι : Type*} (I : Finset ι) (F W : ι → Torus → ℂ)
    (hF : ∀ j ∈ I, MemLp (F j) 2 haar) (hW : ∀ j ∈ I, MemLp (W j) 2 haar)
    (A : Finset ℤ) (hA : A.Nonempty) (k : ℕ) (hk : 0 < k) {η H B K : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ n ∈ A, coefficientGap I F W n ≤ -H)
    (hoff : ∑ j ∈ I, L15.mixedIntegral Set.univ (F j) (W j) ≤ K)
    (hgain : B + η*K < H) {M : ℝ}
    (hlarge : (tupleProbability hA k).squareMass ≤ M →
      ∑ j ∈ I, L15.mixedIntegral (S (tupleProbability hA k) (η^k)) (F j) (W j) ≤ B) :
    (A.card:ℝ)^(2*k)*M < (additiveEnergy k A : ℝ) := by
  have hM : M < (tupleProbability hA k).squareMass := by
    by_contra! hm
    have ha := hlarge hm
    rw [tupleProbability_spectrum hA hk hη] at ha
    exact (not_lt_of_ge ((discrepancy_forces_spectral_mass I F W hF hW A hA hη hgap).trans
      (add_le_add ha (mul_le_mul_of_nonneg_left hoff hη)))) hgain
  rw [tupleProbability_squareMass, lt_div_iff₀ (pow_pos (by exact_mod_cast Finset.card_pos.mpr hA) _)] at hM
  simpa only [mul_comm M] using hM

#print axioms gap_sum_eq_integral
#print axioms discrepancy_forces_spectral_mass
#print axioms energy_of_comparison

end
end GoldbachT12.Endpoint
