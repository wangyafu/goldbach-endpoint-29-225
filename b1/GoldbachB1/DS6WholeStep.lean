import GoldbachB1.DS6CompactGap
import GoldbachB1.StepVarianceTransfer
import Batteries.Tactic.OpenPrivate

/-! The actual clipped DS6 rows have continuous step windows at cutoff `29/225`. -/

open Filter Finset Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open L15 L16

noncomputable section

def signedStepWeight (b : Branch) (X d n : ℕ) : ℂ := (b.coefficient : ℂ) *
  (dsWC b.whole X n - dsWC b.profile X n * unitDensity d n)

def signedStepTransform (b : Branch) (X d : ℕ) : Torus → ℂ :=
  finiteTransform (Y X) (signedStepWeight b X d)

private theorem signedStepWeight_expSum (b : Branch) (X d : ℕ) (α : ℝ) :
    expSum (signedStepWeight b X d) (Y X) α = (b.coefficient : ℂ) * b.stepTransform X d α := by
  delta signedStepWeight Branch.stepTransform DS5Plan.step
  exact expSum_const_mul _ _ _ _

theorem branch_signedStep_window {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (b : Branch)
    (hvar : DS5Variance.StepVariance b.stepTransform t) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X →
      ∀ w : ℝ, (d : ℝ) / X ≤ w →
        squareIntegral (stepWindow d w) (signedStepTransform b X d) ≤
          C * (X : ℝ) * logScale X ^ K * (w + (X : ℝ) ^ (-t)) := by
  obtain ⟨C, K, hC, X₀, hX₀, hvar⟩ := hvar
  let c := b.coefficient
  let J := (512 + Real.pi ^ 2 / 2) * c ^ 2 * C + 1
  refine ⟨J, K, by dsimp only [J]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X₀] with X hX
  intro d hd hdX w hw
  have hX' : 0 < X := by omega
  have hLog : 0 ≤ logScale X := zero_le_one.trans (logScale_one_le (by omega))
  let A := c ^ 2 * (C * (X : ℝ) * logScale X ^ K)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb := squareIntegral_stepWindow_of_expSum_variance hX' hd hdX ht₀ ht₁ hw hA
    (signedStepWeight b X d) (by
      intro H hH hspan
      simp_rw [signedStepWeight_expSum, mul_assoc]
      change gridMean (P X) (grid (P X))
          (fun α ↦ (c : ℂ) * (b.stepTransform X d α * negativeBlock H ((d : ℝ) * α))) ≤ _
      rw [gridMean_const_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simpa only [A, x, L, mul_assoc, logScale] using
        mul_le_mul_of_nonneg_left (hvar X hX d H (by omega) hH hspan) (sq_nonneg c))
  have hW : 0 ≤ w + (X : ℝ) ^ (-t) :=
    add_nonneg ((by positivity : 0 ≤ (d : ℝ) / X).trans hw) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  calc
    _ ≤ (512 + Real.pi ^ 2 / 2) * A * (w + (X : ℝ) ^ (-t)) := hb
    _ = ((512 + Real.pi ^ 2 / 2) * c ^ 2 * C) * (X : ℝ) * logScale X ^ K *
        (w + (X : ℝ) ^ (-t)) := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg X))
      (pow_nonneg hLog K)) hW

open private Witness.wholeFactor Witness.wholeGrid Witness.branchSlot witness_whole_eq witness_grid_valid
  from Goldbach.DoubleSieve6GapAssembly

/-- The DS6 whole-factor variance is computed with the original roughness cutoff.
The clipping changes the decomposed factor and leaves these exact coefficients. -/
theorem compact225_clipped_stepVariance (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (i : Goldbach.DS6.Finite.compact225.GuardedIndex) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    DS5Variance.StepVariance (W.branches ρ i).stepTransform (29 / 225) := by
  let w := Goldbach.DS6.Finite.compact225
  let hc := Goldbach.DS6.Finite.compact225_certificate
  let ρ := w.guardedProfiles H hc W.mesh_pos
  let b := w.guardedBranches W.mesh W.leftBound W.rightBound ρ i
  let U := Witness.wholeFactor H w hc W.mesh_pos i
  have hρ : b.profile = U.profile := by cases i <;> rfl
  have hw : b.whole = U.weight := witness_whole_eq H hc W.mesh_pos W.leftBound W.rightBound i
  have ht : (Witness.wholeGrid w i).roughLayout.cutoff = (29 / 225 : ℝ) := by
    rw [Grid.roughLayout_cutoff, (witness_grid_valid hc (Witness.branchSlot w i).other).exponent_eq]
    change ((29 / 225 : ℚ) : ℝ) = _
    norm_num
  have he : (W.branches ρ i).stepTransform = b.stepTransform := by cases i <;> rfl
  change DS5Variance.StepVariance (W.branches ρ i).stepTransform (29 / 225)
  rw [he, Branch.stepTransform, hw, hρ, ← ht]
  exact U.variance

theorem compact225_clipped_stepWindows (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (i : Goldbach.DS6.Finite.compact225.GuardedIndex) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X →
      ∀ w₀ : ℝ, (d : ℝ) / X ≤ w₀ →
        squareIntegral (stepWindow d w₀) (signedStepTransform (W.branches ρ i) X d) ≤
          C * (X : ℝ) * logScale X ^ K * (w₀ + (X : ℝ) ^ (-(29 / 225 : ℝ))) :=
  branch_signedStep_window (by norm_num) (by norm_num) _ (compact225_clipped_stepVariance H W i)

#print axioms compact225_clipped_stepVariance
#print axioms compact225_clipped_stepWindows

end

end GoldbachT12.B1
