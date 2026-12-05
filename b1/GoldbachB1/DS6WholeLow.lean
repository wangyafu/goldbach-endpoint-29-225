import GoldbachB1.DS6WholeStep
import GoldbachB1.WholeLowTransfer
import Batteries.Tactic.OpenPrivate

/-! The full-grid DS6 low-arc estimate on the same chart as the continuous spectrum. -/

open Filter Finset Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open L15 L16

noncomputable section

open private whole_low_full varianceProxy wholeTransform_eq_proxy from Goldbach.DoubleSieve6Variance
open private primeSide_nu from Goldbach.DoubleSieve5Variance

private theorem signedCentered_gridMean (b : Branch) (p : SRParams) (X : ℕ) (E : Finset ℕ) :
    gridMean (P X) E (expSum (fun n ↦ (b.coefficient : ℂ) * b.center p X n) (Y X)) =
      b.coefficient ^ 2 * gridMean (P X) E (b.wholeTransform p X) := by
  have he : expSum (fun n ↦ (b.coefficient : ℂ) * b.center p X n) (Y X) =
      fun α ↦ (b.coefficient : ℂ) * b.wholeTransform p X α := by
    funext α
    simpa only [Branch.wholeTransform] using
      expSum_const_mul (b.coefficient : ℂ) (b.center p X) (Y X) α
  rw [he, gridMean_const_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- DS6's full low sublevel grid has a fixed power saving. Parseval for its
full norm supplies the normalized coefficient moment for the cell transfer. -/
theorem branch_signedLow_of_wholeOK (b : Branch) (p : RangeParams)
    (hReg : DS5Plan.ProfileRegular b.profile)
    (hWhole : WholeOK (b.wholeTransform p.primeSide) b.stepTransform p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ chart : NarrowFareyChart X,
      squareIntegral {α | chart.height α < (X : ℝ) ^ (1 / 120 : ℝ)}
        (signedCenteredTransform b p.primeSide X) ≤ C * (X : ℝ) ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨D, hD, Xn, _, hnorm⟩ := hWhole.norm
  obtain ⟨Xl, _, hlow⟩ := whole_low_full hWhole.window hReg varianceProxy
  let c := b.coefficient ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  let u (X n : ℕ) := (b.coefficient : ℂ) * b.center p.primeSide X n
  have hFull : ∀ᶠ X : ℕ in atTop,
      gridMean (P X) (grid (P X)) (expSum (u X) (Y X)) ≤ (c * D) * X * logScale X ^ 2 := by
    filter_upwards [eventually_ge_atTop Xn] with X hn
    dsimp only [u]
    rw [signedCentered_gridMean]
    exact (mul_le_mul_of_nonneg_left (hnorm X hn) hc).trans_eq (by dsimp only [x, L, logScale]; ring)
  have hproxy (X : ℕ) : srBmin X varianceProxy.primeSide = (X : ℝ) ^ (1 / 60 : ℝ) := by
    rw [srBmin, primeSide_nu]
    norm_num [x]
  have hGridLow : ∀ᶠ X : ℕ in atTop,
      gridMean (P X) ((grid (P X)).filter fun k ↦ B_k X k < (X : ℝ) ^ (1 / 60 : ℝ))
        (expSum (u X) (Y X)) ≤ c * (X : ℝ) ^ (1 - (1 / 200 : ℝ)) := by
    filter_upwards [eventually_ge_atTop Xl] with X hl
    dsimp only [u]
    rw [signedCentered_gridMean, wholeTransform_eq_proxy]
    apply mul_le_mul_of_nonneg_left _ hc
    simpa only [hproxy X, not_le, x] using hlow X hl
  simpa only [signedCenteredTransform, u] using
    eventually_compact_low_of_grid_bounds u (mul_nonneg hc hD.le) hc hFull hGridLow

theorem compact225_clipped_lowArc (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : RangeParams)
    (i : Goldbach.DS6.Finite.compact225.GuardedIndex) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ chart : NarrowFareyChart X,
      squareIntegral {α | chart.height α < (X : ℝ) ^ (1 / 120 : ℝ)}
        (signedCenteredTransform (W.branches ρ i) p.primeSide X) ≤ C * (X : ℝ) ^ (1 - (1 / 200 : ℝ)) := by
  let w := Goldbach.DS6.Finite.compact225
  let hc := Goldbach.DS6.Finite.compact225_certificate
  let ρ := w.guardedProfiles H hc W.mesh_pos
  let b := w.guardedBranches W.mesh W.leftBound W.rightBound ρ i
  let clipped := W.branches ρ i
  have hProfile : clipped.profile = ρ i := by cases i <;> rfl
  have hWhole : clipped.wholeTransform p.primeSide = b.wholeTransform p.primeSide := by
    cases i <;> rfl
  have hStep : clipped.stepTransform = b.stepTransform := by cases i <;> rfl
  have hInputs := guarded_wholeInputs H (w := w) hc W.mesh_pos W.leftBound W.rightBound i
  refine branch_signedLow_of_wholeOK clipped p ?_ ?_
  · rw [hProfile]
    exact hInputs.1
  · rw [hWhole, hStep]
    exact hInputs.2.2 p

#print axioms compact225_clipped_lowArc

end

end GoldbachT12.B1
