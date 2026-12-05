import GoldbachB1.FareyHeightAlignment
import GoldbachB1.StepVarianceTransfer
import Goldbach.PowerSavingElementary

/-! Transfer the actual DS6 low-height grid norm to the narrow continuous chart. -/

open Filter Finset Goldbach Set

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem eventually_compact_lowHeight_slack :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1 / 120 : ℝ) + 1 ≤ (X : ℝ) ^ (1 / 60 : ℝ) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with X hX hX₁
  let a := (X : ℝ) ^ (1 / 120 : ℝ)
  have ha : 2 ≤ a := hX
  have he : a ^ 2 = (X : ℝ) ^ (1 / 60 : ℝ) := by
    rw [← Real.rpow_natCast a 2, show (↑(2 : ℕ) : ℝ) = 2 by norm_num]
    dsimp only [a]
    rw [← Real.rpow_mul (Nat.cast_nonneg X), show (1 / 120 : ℝ) * 2 = 1 / 60 by norm_num]
  rw [← he]
  change a + 1 ≤ a ^ 2
  nlinarith only [ha, sq_nonneg (a - 1)]

theorem squareIntegral_low_of_expSum_grid {X : ℕ} (hX : 3 ≤ X) {R H A B : ℝ}
    (hRH : R + 1 ≤ H) (hA : 0 ≤ A) (chart : NarrowFareyChart X)
    (hchart : {α | chart.height α < R} = {α | (sampledWideFareyChart X hX).height α < R})
    (u : ℕ → ℂ) (hcoeff : ∑ n ∈ Ioc 0 (Y X), ‖u n‖ ^ 2 ≤ A * (X : ℝ))
    (hgrid : gridMean (P X) ((grid (P X)).filter fun k ↦ B_k X k < H) (expSum u (Y X)) ≤ B) :
    squareIntegral {α | chart.height α < R} (finiteTransform (Y X) u) ≤ 2 * B + Real.pi ^ 2 * A / 4 := by
  let ε := Real.sqrt (Real.pi ^ 2 * A / 8)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hεsq : ε ^ 2 = Real.pi ^ 2 * A / 8 := Real.sq_sqrt (by positivity)
  have hb := sampledFarey_low_square hX hRH hε (Endpoint.continuous_finiteTransform (Y X) u)
    (fun k _ x hx ↦ finiteTransform_frontier_mesh_error (by omega) (le_refl (2 * X)) hx hA u hcoeff)
  rw [hchart]
  refine (by simpa only [finiteTransform_eq_frontier_expSum, hεsq] using hb :
      squareIntegral {α | (sampledWideFareyChart X hX).height α < R} (finiteTransform (Y X) u) ≤
        2 * gridMean (P X) ((grid (P X)).filter fun k ↦ B_k X k < H) (expSum u (Y X)) +
          2 * (Real.pi ^ 2 * A / 8)).trans ?_
  linarith only [hgrid]

/-- The full grid norm supplies the coefficient moment for the low cells.
Its logarithmic sampling error is absorbed without changing the saving. -/
theorem eventually_compact_low_of_grid_bounds (u : ℕ → ℕ → ℂ) {D c : ℝ}
    (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hFull : ∀ᶠ X : ℕ in atTop,
      gridMean (P X) (grid (P X)) (expSum (u X) (Y X)) ≤ D * X * logScale X ^ 2)
    (hLow : ∀ᶠ X : ℕ in atTop,
      gridMean (P X) ((grid (P X)).filter fun k ↦ B_k X k < (X : ℝ) ^ (1 / 60 : ℝ))
        (expSum (u X) (Y X)) ≤ c * (X : ℝ) ^ (1 - (1 / 200 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ chart : NarrowFareyChart X,
      squareIntegral {α | chart.height α < (X : ℝ) ^ (1 / 120 : ℝ)} (finiteTransform (Y X) (u X)) ≤
        C * (X : ℝ) ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xb, _, hbudget⟩ :=
    ps_log_budget_of (Real.pi ^ 2 * D / 4) (1 - 1 / 200) 2 (by norm_num)
  have hπ : 0 ≤ Real.pi ^ 2 * D / 4 := by positivity
  refine ⟨2 * c + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), hFull, hLow, eventually_ge_atTop Xb,
    eventually_compact_lowHeight_slack,
    eventually_farey_lowSet_eq (by norm_num : (0 : ℝ) ≤ 1 / 120) (by norm_num)]
    with X hX hFull hLow hXb hslack hchart
  intro chart
  let A := D * logScale X ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcoeff : ∑ n ∈ Ioc 0 (Y X), ‖u X n‖ ^ 2 ≤ A * (X : ℝ) := by
    have hI : Finset.Ioc 0 (Y X) = Finset.Icc 1 (Y X) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI, ← SieveRangeShell.full_grid_parseval]
    exact hFull.trans_eq (by dsimp only [A]; ring)
  have hε : Real.pi ^ 2 * A / 4 ≤ (X : ℝ) ^ (1 - (1 / 200 : ℝ)) := by
    calc
      _ = (Real.pi ^ 2 * D / 4) * logScale X ^ 2 := by dsimp only [A]; ring
      _ ≤ _ := by
        simpa only [abs_of_nonneg hπ, L, x, logScale] using hbudget X hXb
  have hs := squareIntegral_low_of_expSum_grid hX hslack hA chart
    (hchart chart (sampledWideFareyChart X hX)) (u X) hcoeff hLow
  calc
    _ ≤ 2 * (c * (X : ℝ) ^ (1 - (1 / 200 : ℝ))) + Real.pi ^ 2 * A / 4 := hs
    _ ≤ 2 * (c * (X : ℝ) ^ (1 - (1 / 200 : ℝ))) + (X : ℝ) ^ (1 - (1 / 200 : ℝ)) :=
      add_le_add_right hε _
    _ = _ := by ring

#print axioms eventually_compact_lowHeight_slack
#print axioms squareIntegral_low_of_expSum_grid
#print axioms eventually_compact_low_of_grid_bounds

end

end GoldbachT12.B1
