import GoldbachB1.AggregatePrimeSchur
import GoldbachB1.NarrowArcBridge

/-! Assemble centered slices on one chart with common constants for all cuts. -/

open Filter MeasureTheory

namespace GoldbachT12.B1

open L15 L16 Endpoint

theorem eventually_centeredSlice_of_fourier_estimates {κ : Type*}
    (scale : ℕ → ℕ) (whole : ℕ → ℕ → ℂ) (step : ℕ → ℕ → ℕ → ℂ) (sharp : ℕ → κ → ℕ → ℂ)
    {ρ t δ e : ℝ}
    (hwhole : ∃ Kw : ℝ, 0 < Kw ∧ ∀ᶠ X : ℕ in atTop,
      squareIntegral Set.univ (finiteTransform (scale X) (whole X)) ≤ Kw * X * logScale X ^ 2)
    (hsharp : ∃ Ks : ℝ, 0 < Ks ∧ ∀ᶠ X : ℕ in atTop, ∀ I : κ,
      squareIntegral Set.univ (finiteTransform X (sharp X I)) ≤ Ks * X * logScale X ^ 2)
    (hwindow : ∃ (Kstep : ℝ) (N : ℕ), 0 < Kstep ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X →
      ∀ w : ℝ, (d : ℝ) / X ≤ w → squareIntegral (stepWindow d w) (finiteTransform (scale X) (step X d)) ≤
        Kstep * X * logScale X ^ N * (w + (X : ℝ) ^ (-t)))
    (henvelope : ∃ Kenv : ℝ, 0 < Kenv ∧ ∀ᶠ X : ℕ in atTop, ∀ (chart : NarrowFareyChart X) (d : ℕ),
      0 < d → d ≤ X → ∀ α : Torus,
        ‖finiteTransform (scale X) (whole X) α - finiteTransform (scale X) (step X d) α‖ ≤
          amplitudeEnvelope chart.toFareyChart Kenv e α)
    (hlowest : ∃ Klow : ℝ, 0 < Klow ∧ ∀ᶠ X : ℕ in atTop, ∀ chart : NarrowFareyChart X,
      squareIntegral {α | chart.height α < (X : ℝ) ^ ρ} (finiteTransform (scale X) (whole X)) ≤
        Klow * (X : ℝ) ^ (1 - δ)) :
    ∃ C₀ K₀ : ℝ, 2 ≤ C₀ ∧ 1 ≤ K₀ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ C K : ℝ, C₀ ≤ C → K₀ ≤ K → ∀ (chart : NarrowFareyChart X) (I : κ),
        ∃ v : CenteredSlice X C K ρ t δ e, v.chart.toFareyChart = chart.toFareyChart ∧
          v.F = finiteTransform (scale X) (whole X) ∧ v.W = finiteTransform X (sharp X I) := by
  obtain ⟨Kw, hKw, hw⟩ := hwhole
  obtain ⟨Ks, hKs, hs⟩ := hsharp
  obtain ⟨Kstep, N, hKstep, hstep⟩ := hwindow
  obtain ⟨Kenv, hKenv, henv⟩ := henvelope
  obtain ⟨Klow, hKlow, hlow⟩ := hlowest
  let C₀ := (N : ℝ) + 2
  let K₀ := 1 + (Kw + Ks) + Kstep + Kenv + Klow
  have hC₀ : 2 ≤ C₀ := by dsimp only [C₀]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; linarith
  refine ⟨C₀, K₀, hC₀, hK₀, ?_⟩
  filter_upwards [hw, hs, hstep, henv, hlow, eventually_ge_atTop (1 : ℕ)] with X hw hs hstep henv hlow hX
  intro C K hC hK chart I
  let F := finiteTransform (scale X) (whole X)
  let Fd (d : ℕ) := finiteTransform (scale X) (step X d)
  let V := finiteTransform X (sharp X I)
  let L := logScale X
  have hL : 1 ≤ L := logScale_one_le hX
  have hC₂ : (2 : ℝ) ≤ C := hC₀.trans hC
  have hCN : (N : ℝ) ≤ C := (show (N : ℝ) ≤ C₀ by dsimp only [C₀]; linarith).trans hC
  have hLC₂ : L ^ 2 ≤ L ^ C := by
    rw [← Real.rpow_natCast L 2]
    exact Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hC₂)
  have hLCN : L ^ N ≤ L ^ C := by
    rw [← Real.rpow_natCast L N]
    exact Real.rpow_le_rpow_of_exponent_le hL hCN
  have hKpos : 0 ≤ K := zero_le_one.trans (hK₀.trans hK)
  refine ⟨{
    chart := narrowToWide hX chart
    F := F
    Fd := Fd
    W := V
    F_measurable := (continuous_finiteTransform ..).measurable
    F_lp := finiteTransform_memLp ..
    Fd_lp := fun _ _ _ ↦ finiteTransform_memLp ..
    W_lp := finiteTransform_memLp ..
    total_square := ?_
    low_square := ?_
    envelope := ?_
    windows := ?_ }, rfl, rfl, rfl⟩
  · have hKsum : Kw + Ks ≤ K := by dsimp only [K₀] at hK; linarith
    calc
      _ ≤ Kw * X * L ^ 2 + Ks * X * L ^ 2 := add_le_add hw (hs I)
      _ = (Kw + Ks) * X * L ^ 2 := by ring
      _ ≤ K * X * L ^ C := mul_le_mul
        (mul_le_mul_of_nonneg_right hKsum (Nat.cast_nonneg X)) hLC₂ (sq_nonneg L) (by positivity)
  · have hk : Klow ≤ K := by dsimp only [K₀] at hK; linarith
    exact (hlow chart).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  · intro d hd hdX α _
    have hk : Kenv ≤ K := by dsimp only [K₀] at hK; linarith
    refine (henv chart d hd hdX α).trans ?_
    have hpα : 0 < chart.toFareyChart.height α := by
      unfold FareyChart.height
      exact mul_pos (Nat.cast_pos.mpr (chart.denominator_pos α)) (by positivity)
    change Kenv * (X : ℝ) ^ e * ((X : ℝ) / chart.toFareyChart.height α) ≤
      K * (X : ℝ) ^ e * ((X : ℝ) / chart.toFareyChart.height α)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)
  · intro d hd hdX u hu _
    have hk : Kstep ≤ K := by dsimp only [K₀] at hK; linarith
    have hu₀ : 0 ≤ u := (show 0 ≤ (d : ℝ) / X by positivity).trans hu
    refine (hstep d hd hdX u hu).trans ?_
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ u + (X : ℝ) ^ (-t) by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg X)) hLCN (by positivity) (by positivity)

#print axioms eventually_centeredSlice_of_fourier_estimates

end GoldbachT12.B1
