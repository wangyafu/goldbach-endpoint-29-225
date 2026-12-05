import GoldbachB1.ContinuousSpectrum
import GoldbachT12.Endpoint.PrefixPullback

/-! Apply the proved L20 and L11 transfers with a variable set threshold. -/

open Filter MeasureTheory

namespace GoldbachT12.B1

theorem variableThreshold_wideSet_to_narrowProbability {a₀ a₁ C s δ τ : ℝ}
    (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2) (ha : a₀ + 2 * s < a₁)
    (hδ : s < δ) (hτ : 2 * s < τ) : ∀ᶠ X : ℕ in atTop,
    ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart X) (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((X : ℝ) * logScale X^C) → p.squareMass ≤ (X : ℝ)^(-a₁) →
      0 < σ → σ⁻¹ ≤ (X : ℝ)^s * logScale X^C → σ ≤ 1 →
      ∀ (F : Torus → ℂ), MemLp F 2 haar → ∀ D : ℝ, 0 ≤ D →
      (∀ (A : Finset ℤ) (η : ℝ), (X : ℝ)^a₀ ≤ (A.card : ℝ) →
        (↑A : Set ℤ) ⊆ Set.Icc (X : ℤ) (2 * X) → 0 < η → (η^2)⁻¹ ≤ (X : ℝ)^τ →
        L15.squareIntegral ({α | (X : ℝ)^(1 / 120 : ℝ) ≤ wide.height α} ∩ setSpectrum A η) F ≤
          D * (X : ℝ)^(1 - δ)) →
      L15.squareIntegral (S' p σ (1 / 60) narrow.toFareyChart) F ≤ D * (X : ℝ)^(1 - (δ - s) / 2) := by
  filter_upwards [Endpoint.l20_wideSet_to_narrowProbability hC hs hs₂ ha hδ,
    scaled_spectrum_threshold (d := 2) (by norm_num) (zero_le_one.trans hC) hτ] with X htransfer hbudget
  intro narrow wide p σ hspan hmass hσ hσlo hσhi F hF D hD hset
  apply htransfer narrow wide p σ hspan hmass hσ hσlo hσhi F hF D hD
  exact fun A hA hsub ↦ hset A (σ / 2) hA hsub (by positivity) (hbudget hσ hσlo)

theorem variableThreshold_prefixSet_to_narrowProbability {a₀ a₁ C s δ τ : ℝ}
    (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2) (ha : a₀ + 2 * s < a₁)
    (hδ : s < δ) (hτ : 2 * s < τ) : ∀ᶠ Y : ℕ in atTop,
    ∀ {X m : ℕ}, 0 < m → X ≤ m * Y → ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart Y)
      (p : ProbabilityWeight) (σ ρ ρ' S₀ : ℝ),
      p.HasSpanAtMost S₀ → S₀ / (m : ℝ) + 1 ≤ (Y : ℝ) * logScale Y^C →
      (4 * (m : ℝ) / σ)^2 * p.squareMass ≤ (Y : ℝ)^(-a₁) →
      0 < σ → (σ / 2)⁻¹ ≤ (Y : ℝ)^s * logScale Y^C → σ ≤ 1 →
      2 * ((m : ℝ) * (Y : ℝ)^ρ') < Nat.sqrt X → (m : ℝ) * (Y : ℝ)^ρ' < (X : ℝ)^ρ →
      ∀ (F : Torus → ℂ), MemLp F 2 haar → ∀ D : ℝ, 0 ≤ D →
      (∀ (A : Finset ℤ) (η : ℝ), (Y : ℝ)^a₀ ≤ (A.card : ℝ) →
        (↑A : Set ℤ) ⊆ Set.Icc (Y : ℤ) (2 * Y) → 0 < η → (η^2)⁻¹ ≤ (Y : ℝ)^τ →
        L15.squareIntegral ({α | (Y : ℝ)^ρ' ≤ wide.height α} ∩ setSpectrum A η) F ≤
          D * (Y : ℝ)^(1 - δ)) →
      L15.squareIntegral (S' p σ ρ narrow.toFareyChart) (fun α ↦ F (m • α)) ≤
        (m : ℝ) * (D * (Y : ℝ)^(1 - (δ - s) / 2)) := by
  filter_upwards [Endpoint.l11_l20_prefixSet_to_narrowProbability hC hs hs₂ ha hδ,
    scaled_spectrum_threshold (d := 2) (by norm_num) (zero_le_one.trans hC) hτ] with Y htransfer hbudget
  intro X m hm hXY narrow wide p σ ρ ρ' S₀ hspan hspanY hmass hσ hσlo hσhi hsmall hcut F hF D hD hset
  apply htransfer hm hXY narrow wide p σ ρ ρ' S₀ hspan hspanY hmass hσ hσlo hσhi hsmall hcut F hF D hD
  have hσquarter : ((σ / 4)^2)⁻¹ ≤ (Y : ℝ)^τ := by
    have hb := hbudget (η := σ / 2) (by positivity) hσlo
    simpa only [show σ / 2 / 2 = σ / 4 by ring] using hb
  exact fun A hA hsub ↦ hset A (σ / 4) hA hsub (by positivity) hσquarter

#print axioms variableThreshold_wideSet_to_narrowProbability
#print axioms variableThreshold_prefixSet_to_narrowProbability

end GoldbachT12.B1
