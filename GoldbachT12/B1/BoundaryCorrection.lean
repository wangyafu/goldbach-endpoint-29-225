import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Preserving the comparison sign and its positive mean after inward clipping. -/

open MeasureTheory Set

namespace GoldbachT12.B1

noncomputable section

def boundaryCorrected {Z : Type*} (wall : Set Z) (bound : ℝ) (clipped : Z → ℝ) : Z → ℝ :=
  fun z ↦ clipped z - wall.indicator (fun _ ↦ bound) z

theorem boundaryCorrected_pointwise {Z : Type*} {wall : Set Z} {bound : ℝ}
    {original clipped : Z → ℝ}
    (hagree : ∀ z ∉ wall, clipped z = original z)
    (hdiff : ∀ z ∈ wall, |clipped z - original z| ≤ bound) (z : Z) :
    boundaryCorrected wall bound clipped z ≤ original z ∧
      original z - boundaryCorrected wall bound clipped z ≤ wall.indicator (fun _ ↦ 2*bound) z := by
  by_cases hz : z ∈ wall
  · obtain ⟨hl, hu⟩ := abs_le.mp (hdiff z hz)
    simp only [boundaryCorrected, indicator_of_mem hz]
    exact ⟨by linarith only [hu], by linarith only [hl]⟩
  · simp [boundaryCorrected, indicator_of_notMem hz, hagree z hz]

theorem boundaryCorrected_mean {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {wall : Set Z} (hm : MeasurableSet wall) {bound margin : ℝ} {original clipped : Z → ℝ}
    (hclip : Integrable clipped μ) (horiginal : Integrable original μ)
    (hagree : ∀ z ∉ wall, clipped z = original z)
    (hdiff : ∀ z ∈ wall, |clipped z-original z| ≤ bound)
    (hmean : margin ≤ ∫ z, original z ∂μ) (hwall : 2*bound*μ.real wall < margin) :
    0 < ∫ z, boundaryCorrected wall bound clipped z ∂μ := by
  have hI (c : ℝ) : Integrable (wall.indicator (fun _ ↦ c)) μ :=
    (integrable_const c).indicator hm
  have hcorrected : Integrable (boundaryCorrected wall bound clipped) μ :=
    hclip.sub (hI bound)
  have hbudget := integral_mono (horiginal.sub hcorrected) (hI (2*bound))
    (fun z ↦ (boundaryCorrected_pointwise hagree hdiff z).2)
  change (∫ z, original z - boundaryCorrected wall bound clipped z ∂μ) ≤
    (∫ z, wall.indicator (fun _ ↦ 2*bound) z ∂μ) at hbudget
  rw [integral_sub horiginal hcorrected, integral_indicator hm, setIntegral_const, smul_eq_mul] at hbudget
  rw [mul_comm] at hbudget
  linarith only [hbudget, hmean, hwall]

#print axioms boundaryCorrected_pointwise
#print axioms boundaryCorrected_mean

end

end GoldbachT12.B1
