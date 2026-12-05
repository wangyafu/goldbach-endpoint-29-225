import GoldbachB1.DS6CompactGap
import GoldbachB1.StepVarianceTransfer

/-! Transfer the exact guarded whole-factor variance from the grid to Haar measure. -/

open Finset MeasureTheory Filter Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16

noncomputable section

/-- The discrete prime-side record is used only to realize the whole-factor
variance for a given row exponent `r`. -/
def compactWholeRecord (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 400) : RangeParams where
  t := 29 / 225
  a := 3 / 20
  eighth_lt := by norm_num
  gap := by norm_num
  a_lt := by norm_num
  r := r
  r_pos := hr
  r_le := hr'.trans (by norm_num)
  stop_slack := by linarith

theorem signedCenteredTransform_square_eq_grid (b : Branch) (p : SRParams) (X : ℕ) :
    squareIntegral Set.univ (signedCenteredTransform b p X) =
      |b.coefficient| ^ 2 * gridMean (P X) (grid (P X)) (b.wholeTransform p X) := by
  simpa only [signedCenteredTransform, Branch.wholeTransform, Complex.norm_real, Real.norm_eq_abs] using
    squareIntegral_finiteTransform_scale_eq_gridMean X (b.coefficient : ℂ) (b.center p X)

/-- The whole and decomposed transforms of every actual compact row have
simultaneous `K X logScale²` bounds in both squared norm and mixed norm. -/
theorem compact225_clipped_wholeCircle (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : RangeParams) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    let B := W.branches ρ
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ i : w.GuardedIndex,
      let F := signedCenteredTransform (B i) p.primeSide X
      let W' := decomposedTransform (B i) X
      squareIntegral Set.univ F + squareIntegral Set.univ W' ≤ 2 * K * X * logScale X ^ 2 ∧
        mixedIntegral Set.univ F W' ≤ K * X * logScale X ^ 2 := by
  let w := Goldbach.DS6.Finite.compact225
  let hc := Goldbach.DS6.Finite.compact225_certificate
  let ρ := w.guardedProfiles H hc W.mesh_pos
  let B := W.branches ρ
  let G := w.guardedBranches W.mesh W.leftBound W.rightBound ρ
  have hSame (i : w.GuardedIndex) : (B i).wholeTransform p.primeSide = (G i).wholeTransform p.primeSide := by
    cases i <;> rfl
  have hEach (i : w.GuardedIndex) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      squareIntegral Set.univ (signedCenteredTransform (B i) p.primeSide X) ≤ C * X * logScale X ^ 2 := by
    obtain ⟨C, hC, X₀, _, hBound⟩ := ((guarded_wholeInputs H hc W.mesh_pos W.leftBound W.rightBound i).2.2 p).norm
    let C' := |(B i).coefficient| ^ 2 * C + 1
    refine ⟨C', by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop X₀] with X hX
    rw [signedCenteredTransform_square_eq_grid, hSame i]
    have hGrid : gridMean (P X) (grid (P X)) ((G i).wholeTransform p.primeSide X) ≤
        C * (X : ℝ) * logScale X ^ 2 := hBound X hX
    calc
      _ ≤ |(B i).coefficient| ^ 2 * (C * (X : ℝ) * logScale X ^ 2) :=
        mul_le_mul_of_nonneg_left hGrid (sq_nonneg _)
      _ ≤ _ := by
        dsimp only [C']
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (sq_nonneg (logScale X))]
  obtain ⟨D, _, hDecomp⟩ := W.exists_decomposed_abs_bound hc ρ
  refine eventually_wholeCircle_of_coefficient_bound (D := D)
    (fun X i ↦ signedCenteredTransform (B i) p.primeSide X)
    (fun X i n ↦ ((B i).decomposed X n : ℂ)) (fun _ _ ↦ finiteTransform_memLp ..) hEach ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX
  intro i n
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hDecomp X hX i n

#print axioms signedCenteredTransform_square_eq_grid
#print axioms compact225_clipped_wholeCircle

end

end GoldbachT12.B1
