import GoldbachT12.L15.FareyEnvelope
import GoldbachT12.L15.L2

/-! Squaring the Type I envelope on a probability spectrum. -/

open MeasureTheory

namespace GoldbachT12.Endpoint

theorem probabilitySpectrum_measureReal_le (p : ProbabilityWeight) {σ : ℝ} (hσ : 0 < σ)
    {U : Set Torus} (hU : MeasurableSet U) (hsub : U ⊆ S p σ) :
    haar.real U ≤ (σ^2)⁻¹*p.squareMass := by
  have hi : Integrable (fun α ↦ ‖p.fourier α‖^2) haar :=
    L15.integrable_of_continuous_compact ((L15.continuous_probability_fourier p).norm.pow 2)
  have hc : ∫ α in U, σ^2 ∂haar ≤ ∫ α in U, ‖p.fourier α‖^2 ∂haar := by
    refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hU (fun α hα ↦ ?_)
    exact pow_le_pow_left₀ hσ.le (hsub hα) 2
  have hf : (∫ α in U, ‖p.fourier α‖^2 ∂haar) ≤ p.squareMass := by
    rw [← L15.integral_sq_fourier p]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hc
  have hσz : 0 < σ^2 := pow_pos hσ 2
  have h := (le_inv_mul_iff₀ hσz).mpr (hc.trans hf)
  exact h

theorem typeI_squareIntegral_of_envelope {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ D A K : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y → ((x-y).natAbs.divisors.card:ℝ) ≤ D)
    {F : Torus → ℂ} (hF : MemLp F 2 haar)
    (hpoint : ∀ α ∈ S' p σ ρ chart.toFareyChart, ‖F α‖ ≤ K*(A+(X:ℝ)/chart.toFareyChart.height α)) :
    L15.squareIntegral (S' p σ ρ chart.toFareyChart) F ≤ 2*K^2 *
      (A^2*((σ^2)⁻¹*p.squareMass) +
      16*(Nat.log 2 (3*X)+1:ℝ)^2*(σ^2)⁻¹*X*(p.squareMass+D/(X:ℝ)^ρ)) := by
  let U := S' p σ ρ chart.toFareyChart
  let g (α : Torus) := ((X:ℝ)/chart.toFareyChart.height α)^2
  have hU : MeasurableSet U := L15.measurableSet_upper_spectrum ..
  have hg : Integrable g haar := by
    refine (integrable_const ((X:ℝ)^2)).mono'
      ((measurable_const.div (L15.farey_height_measurable chart.toFareyChart)).pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun α ↦ ?_
    have h₁ := L15.farey_height_ge_one chart.toFareyChart α
    change ‖((X:ℝ)/chart.toFareyChart.height α)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) h₁) 2
  have hbound (α : Torus) (hα : α ∈ U) : ‖F α‖^2 ≤ (2*K^2)*(A^2+g α) := by
    have ht : (A+(X:ℝ)/chart.toFareyChart.height α)^2 ≤ 2*(A^2+g α) := by
      dsimp only [g]
      nlinarith only [sq_nonneg (A-(X:ℝ)/chart.toFareyChart.height α)]
    calc
      _ ≤ (K*(A+(X:ℝ)/chart.toFareyChart.height α))^2 := pow_le_pow_left₀ (norm_nonneg _) (hpoint α hα) _
      _ = K^2*(A+(X:ℝ)/chart.toFareyChart.height α)^2 := mul_pow ..
      _ ≤ K^2*(2*(A^2+g α)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = _ := by ring
  have hm := probabilitySpectrum_measureReal_le p hσ hU (fun _ h ↦ h.1)
  have hE := L15.integral_farey_envelope hX chart p (ρ := ρ) hσ hD hdiv
  calc
    _ ≤ ∫ α in U, (2*K^2)*(A^2+g α) ∂haar :=
      setIntegral_mono_on (hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).integrableOn
        (((integrable_const _).add hg).const_mul _).integrableOn hU hbound
    _ = 2*K^2*(A^2*haar.real U+ ∫ α in U, g α ∂haar) := by
      rw [integral_const_mul,integral_add (integrable_const _).integrableOn hg.integrableOn,
        setIntegral_const, smul_eq_mul,mul_comm (haar.real U)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hE) (by positivity)

#print axioms probabilitySpectrum_measureReal_le
#print axioms typeI_squareIntegral_of_envelope

end GoldbachT12.Endpoint
