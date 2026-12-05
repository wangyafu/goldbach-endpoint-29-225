import GoldbachT12.Comparison.OrderedSimplexVolume
import GoldbachT12.Comparison.ArchivedSimplexMass
import GoldbachT12.Comparison.CellMassSum

/-! Vertex and volume certificates for a projected partition of an ordered slice. -/

open MeasureTheory Set
open scoped BigOperators Matrix

namespace GoldbachT12.T12

noncomputable section

def rationalSimplexRegion {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (hd : (simplexEdgeMatrix v).det ≠ 0) : Set (Fin n → ℝ) :=
  projectedSimplexMap (fun j i ↦ (v j i : ℝ))
    (fun he ↦ hd (Rat.cast_eq_zero.mp ((cast_simplexEdgeDet v).trans he))) '' coordinateSimplex n 1

theorem rationalSimplexRegion_volume_real {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (hd : (simplexEdgeMatrix v).det ≠ 0) :
    volume.real (rationalSimplexRegion v hd) = rationalProjectedVolume v := by
  unfold rationalSimplexRegion
  rw [projectedSimplex_volume_real]
  simp [rationalProjectedVolume, cast_simplexEdgeDet]

theorem rationalSimplexRegion_isCompact {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (hd : (simplexEdgeMatrix v).det ≠ 0) : IsCompact (rationalSimplexRegion v hd) :=
  projectedSimplex_isCompact _ _

theorem rationalSimplexRegion_subset_ordered {m : ℕ} {cut : ℚ}
    (v : Fin (m+2) → Fin (m+2) → ℚ) (hd : (simplexEdgeMatrix v).det ≠ 0)
    (hsum : ∀ j, ∑ i, v j i = 1) (hlo : ∀ j, cut ≤ v j 0) (hord : ∀ j, Monotone (v j)) :
    rationalSimplexRegion v hd ⊆ orderedTruncatedSlice m cut := by
  rintro y ⟨x, hx, rfl⟩
  let w : Fin (m+2) → Fin (m+2) → ℝ := fun j i ↦ v j i
  let y := projectedSimplexMap w
    (fun he ↦ hd (Rat.cast_eq_zero.mp ((cast_simplexEdgeDet v).trans he))) x
  have hy (i : Fin (m+2)) : completeProjectedPoint y i = affineSimplexCoordinate w i x :=
    complete_projectedSimplexMap w _ (fun j ↦ by dsimp [w]; exact_mod_cast hsum j) x i
  have hfirst : (cut : ℝ) ≤ completeProjectedPoint y 0 := by
    rw [hy]
    change (cut : ℝ) ≤ ∑ j, barycentric x j * w j 0
    calc
      (cut : ℝ) = ∑ j, barycentric x j * (cut : ℝ) := by rw [← Finset.sum_mul, barycentric_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by dsimp [w]; exact_mod_cast hlo j) (barycentric_nonneg hx j)
  have hmon : Monotone (completeProjectedPoint y) := by
    intro i k hik
    rw [hy, hy]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by dsimp [w]; exact_mod_cast hord j hik) (barycentric_nonneg hx j)
  change (cut : ℝ) ≤ y 0 ∧ Monotone y ∧ y (Fin.last m) ≤ 1-∑ i, y i
  refine ⟨?_, fun i j hij ↦ ?_, ?_⟩
  · simpa [completeProjectedPoint] using hfirst
  · simpa only [completeProjectedPoint, Fin.snoc_castSucc] using
      hmon (show i.castSucc ≤ j.castSucc from hij)
  · simpa only [completeProjectedPoint, Fin.snoc_castSucc, Fin.snoc_last] using
      hmon (Fin.le_last (Fin.last m).castSucc)

theorem orderedTruncatedSlice_density_integrable (m : ℕ) {cut : ℝ} (hcut : 0 < cut) :
    IntegrableOn (fun y ↦ ∏ i, (completeProjectedPoint y i)⁻¹) (orderedTruncatedSlice m cut) := by
  apply ContinuousOn.integrableOn_compact (orderedTruncatedSlice_isCompact m cut)
  refine continuousOn_finsetProd _ fun i _ ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [completeProjectedPoint, Fin.snoc_last]
    refine (continuous_const.sub (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))).continuousOn.inv₀
      (fun y hy ↦ ?_)
    exact (hcut.trans_le (hy.1.trans ((hy.2.1 (Fin.zero_le _)).trans hy.2.2))).ne'
  · simp only [completeProjectedPoint, Fin.snoc_castSucc]
    exact (continuous_apply j).continuousOn.inv₀ fun y hy ↦
      (hcut.trans_le (hy.1.trans (hy.2.1 (Fin.zero_le j)))).ne'

#print axioms rationalSimplexRegion_volume_real
#print axioms rationalSimplexRegion_isCompact
#print axioms rationalSimplexRegion_subset_ordered
#print axioms orderedTruncatedSlice_density_integrable

end
end GoldbachT12.T12
