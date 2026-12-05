import GoldbachT12.Comparison.SimplexMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Affine change of variables from the normalized coordinate simplex to Lebesgue measure. -/

open MeasureTheory Set
open scoped ENNReal

namespace GoldbachT12.T12

noncomputable section

def simplexAffineMap {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft v)

theorem simplexAffineMap_continuous {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) : Continuous (simplexAffineMap e v) := by
  change Continuous (fun x ↦ v + e x)
  exact continuous_const.add e.toContinuousLinearEquiv.continuous

private theorem simplexAffineMap_map_volume {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) (hdet : LinearMap.det e.toLinearMap ≠ 0) :
    Measure.map (simplexAffineMap e v) volume = ENNReal.ofReal |LinearMap.det e.toLinearMap|⁻¹ • volume := by
  have he : Continuous (fun x : Fin n → ℝ ↦ e.toLinearMap x) := e.toContinuousLinearEquiv.continuous
  have ht := measurePreserving_add_left volume v
  change Measure.map ((fun x ↦ v+x) ∘ e.toLinearMap) volume = _
  rw [← Measure.map_map ht.measurable he.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    Measure.map_smul,ht.map_eq,abs_inv]

theorem integral_simplexAffineImage {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ y in simplexAffineMap e v '' coordinateSimplex n 1, f y) =
      (|LinearMap.det e.toLinearMap|/(n.factorial:ℝ)) * (∫ x, f (simplexAffineMap e v x) ∂normalizedSimplexMeasure n) := by
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
    exact LinearMap.ker_eq_bot.mpr e.injective
  let A := simplexAffineMap e v
  let s := coordinateSimplex n 1
  let D := |LinearMap.det e.toLinearMap|
  have hD : 0 < D := abs_pos.mpr hdet
  have hmap := A.measurableEmbedding.setIntegral_map (μ := volume) f (A '' s)
  rw [Set.preimage_image_eq s A.injective,simplexAffineMap_map_volume e v hdet] at hmap
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le),smul_eq_mul] at hmap
  change D⁻¹*(∫ y in A '' s, f y) = ∫ x in s, f (A x) at hmap
  change (∫ y in A '' s, f y) = D/(n.factorial:ℝ) * (∫ x, f (A x) ∂normalizedSimplexMeasure n)
  rw [normalizedSimplexMeasure,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,← hmap]
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem simplexAffineImage_volume_real {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) :
    volume.real (simplexAffineMap e v '' coordinateSimplex n 1) = |LinearMap.det e.toLinearMap|/(n.factorial:ℝ) := by
  simpa [setIntegral_const,smul_eq_mul] using integral_simplexAffineImage e v (fun _ ↦ (1:ℝ))

theorem simplexAffineImage_volume_real_of_radius {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (simplexAffineMap e v '' coordinateSimplex n R) =
      |LinearMap.det e.toLinearMap| * (R^n/(n.factorial:ℝ)) := by
  have hd : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
    exact LinearMap.ker_eq_bot.mpr e.injective
  let A := simplexAffineMap e v
  let s := coordinateSimplex n R
  have he : (Measure.map A volume) (A '' s) = volume s := by
    rw [A.measurableEmbedding.map_apply, Set.preimage_image_eq s A.injective]
  rw [simplexAffineMap_map_volume e v hd, Measure.smul_apply, smul_eq_mul] at he
  have hD : 0 < |LinearMap.det e.toLinearMap| := abs_pos.mpr hd
  have hm := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le)] at hm
  change |LinearMap.det e.toLinearMap|⁻¹ * volume.real (A '' s) = volume.real s at hm
  change volume.real (A '' s) = _
  rw [← coordinateSimplex_volume_real_of_radius n hR, ← hm]
  simp [← mul_assoc, mul_inv_cancel₀ hD.ne']

#print axioms integral_simplexAffineImage
#print axioms simplexAffineImage_volume_real
#print axioms simplexAffineImage_volume_real_of_radius

end
end GoldbachT12.T12
