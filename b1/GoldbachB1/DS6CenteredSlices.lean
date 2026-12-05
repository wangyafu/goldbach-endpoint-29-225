import GoldbachB1.CenteredSliceAssembly
import GoldbachB1.DS6SharpFamily
import GoldbachB1.DS6WholeCircle
import GoldbachB1.DS6WholeEnvelope
import GoldbachB1.DS6WholeLow

/-! The whole factor of a guarded row and any of its sharp cuts satisfy the
common L15 estimates with constants uniform over the cut interval. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS6 Goldbach.DS6.Pieces

namespace GoldbachT12.B1

open Endpoint L15 L16

theorem eventually_compact225_centeredSlice (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : RangeParams) (hp : srNu p.primeSide = 1 / 30)
    (i : Goldbach.DS6.Finite.compact225.GuardedIndex) (g : Grid) (D : Table) (hD : D.Valid) {e : ℝ} (he : 0 < e) :
    let w := Goldbach.DS6.Finite.compact225
    let B := W.branches (w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos)
    ∃ C₀ K₀ : ℝ, 2 ≤ C₀ ∧ 1 ≤ K₀ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ C K : ℝ, C₀ ≤ C → K₀ ≤ K → ∀ (chart : NarrowFareyChart X) (I : ℝ × ℝ),
        ∃ v : CenteredSlice X C K (1 / 120) (29 / 225) (1 / 200) e,
          v.chart.toFareyChart = chart.toFareyChart ∧
          v.F = signedCenteredTransform (B i) p.primeSide X ∧
          v.W = finiteTransform X (fun n ↦ (sharpWeight g D (29 / 225) (fun _ ↦ I) X n : ℂ)) := by
  dsimp only
  let w := Goldbach.DS6.Finite.compact225
  let b := W.branches (w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos) i
  obtain ⟨Kw, hKw, hw⟩ := compact225_clipped_wholeCircle H W p
  exact eventually_centeredSlice_of_fourier_estimates Y
    (fun X n ↦ (b.coefficient : ℂ) * b.center p.primeSide X n) (signedStepWeight b)
    (fun X (I : ℝ × ℝ) n ↦ (sharpWeight g D (29 / 225) (fun _ ↦ I) X n : ℂ))
    (ρ := 1 / 120) (t := 29 / 225) (δ := 1 / 200) (e := e)
    ⟨2 * Kw, by positivity, hw.mono fun X h ↦
      (le_add_of_nonneg_right (squareIntegral_nonneg Set.univ (decomposedTransform b X))).trans (h i).1⟩
    (eventually_sharpWeight_total_square g D hD (by norm_num : (1 / 8 : ℝ) < 29 / 225))
    (compact225_clipped_stepWindows H W i)
    (compact225_clipped_stepEnvelope H W p.primeSide hp i he)
    (compact225_clipped_lowArc H W p i)

#print axioms eventually_compact225_centeredSlice

end GoldbachT12.B1
