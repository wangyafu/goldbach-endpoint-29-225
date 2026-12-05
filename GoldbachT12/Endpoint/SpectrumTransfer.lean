import GoldbachT12.L20_ProbSpectrumCover
import GoldbachT12.L15.L2

/-! L20 in the real square-integral form used by the endpoint spectral estimates. -/

open MeasureTheory Filter

namespace GoldbachT12.Endpoint

private theorem squareIntegral_to_lintegral (H : Set Torus) {F : Torus → ℂ} (hF : MemLp F 2 haar) :
    ENNReal.ofReal (L15.squareIntegral H F) = ∫⁻ α in H, ENNReal.ofReal (‖F α‖^2) ∂haar :=
  ofReal_integral_eq_lintegral_ofReal (hF.integrable_norm_pow (by decide)).integrableOn
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))

theorem l20_squareIntegralTransfer {a₀ a₁ C s δ : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2)
    (ha : a₀+2*s < a₁) (hδ : s < δ) : ∀ᶠ Y : ℕ in atTop, ∀ (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((Y:ℝ)*logScale Y^C) → p.squareMass ≤ (Y:ℝ)^(-a₁) →
      0 < σ → σ⁻¹ ≤ (Y:ℝ)^s*logScale Y^C → σ ≤ 1 →
      ∀ (H : Set Torus) (F : Torus → ℂ), MemLp F 2 haar → ∀ (D : ℝ), 0 ≤ D →
      (∀ a : Finset ℤ, (Y:ℝ)^a₀ ≤ (a.card:ℝ) → (↑a : Set ℤ) ⊆ Set.Icc (Y:ℤ) (2*Y) →
        L15.squareIntegral (H ∩ setSpectrum a (σ/2)) F ≤ D*(Y:ℝ)^(1-δ)) →
      L15.squareIntegral (H ∩ S p σ) F ≤ D*(Y:ℝ)^(1-(δ-s)/2) := by
  filter_upwards [l20_scaledIntegralTransfer hC hs hs₂ ha hδ] with Y h
  intro p σ hspan hmass hσ hσlo hσhi H F hF D hD hset
  have hspectral := h p σ hspan hmass hσ hσlo hσhi H (fun α ↦ ENNReal.ofReal (‖F α‖^2)) D hD
    (fun a ha ha' ↦ by
      rw [← squareIntegral_to_lintegral _ hF]
      exact ENNReal.ofReal_le_ofReal (hset a ha ha'))
  rw [← squareIntegral_to_lintegral _ hF] at hspectral
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hspectral

#print axioms l20_squareIntegralTransfer

end GoldbachT12.Endpoint
