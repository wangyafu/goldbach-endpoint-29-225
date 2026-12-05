import GoldbachB1.DS6WideCharts
import GoldbachB1.ContinuousSpectrumTransfer
import Goldbach.DoubleSieve6AnalyticEnergyShell
import Goldbach.DoubleSieve5TypeI2ShellLarge
import Goldbach.DoubleSieve5TypeI2ShellSpectrum

/-! An estimate for an actual upstream box on a continuous set spectrum.
The threshold is a variable on each spectrum, including after prefix transfer. -/

open Filter MeasureTheory
open Goldbach Goldbach.DS5Plan Goldbach.DoubleSieve5TypeI2Shell

namespace GoldbachT12.B1

noncomputable def circleBoxSum (X : ℕ) (b : TwoSmoothBox) : Torus → ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (boxSum X b)

theorem circleBoxSum_coe (X : ℕ) (b : TwoSmoothBox) {y : ℝ} (hy : y ∈ Set.Ico 0 1) :
    circleBoxSum X b (y : Torus) = boxSum X b y :=
  AddCircle.liftIco_zero_coe_apply hy

theorem continuous_circleBoxSum (X : ℕ) (b : TwoSmoothBox) : Continuous (circleBoxSum X b) := by
  apply AddCircle.liftIco_zero_continuous _ (continuous_boxSum X b).continuousOn
  simpa [boxSum] using (boxSumWith_add_int X b (fun _ _ _ ↦ True) 0 1).symm

theorem ds6_box_set_spectrum_continuous (H : DirichletLZerosOnLine) {a σ ρ r s K : ℝ}
    {family : ℕ → Set TwoSmoothBox} (hr : 0 < r) (hr' : r < 1 / 400)
    (ha : 2000 * r ≤ a) (ha' : a < 1 / 6) (hσ : 2000 * r ≤ σ)
    (hρ : 2 * r ≤ ρ) (hs : s ≤ r / 4) (hK : 1 ≤ K) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (chart : WideFareyChart X) (A : Finset ℤ) (b : TwoSmoothBox) {η : ℝ},
        0 < η → (↑A : Set ℤ) ⊆ Set.Icc (X : ℤ) (2 * X) → (X : ℝ)^a ≤ (A.card : ℝ) →
        (η^2)⁻¹ ≤ (X : ℝ)^s → b ∈ family X → FixedBox X b K → b.short ≤ (X : ℝ)^(1 / 8 + a / 4 - σ) →
        L15.squareIntegral ({α | (X : ℝ)^ρ ≤ chart.height α} ∩ setSpectrum A η) (circleBoxSum X b) ≤
          C * (X : ℝ)^(1 - 3 * r / 4) := by
  obtain ⟨C, hC, XR, _, hretained⟩ := Goldbach.DS6.retained_square_of_charts H hr hr' ha hσ ha' hK hf
  obtain ⟨XL, _, hlarge⟩ := eventually_large_side_pointwise (a := a) (ρ := ρ) (r := r) (ε := r / 8)
    (by linarith) hK (by positivity) hf
  obtain ⟨XN, _, hsize⟩ := ps_log_budget_of (K + 1) (σ / 2) 0 (by linarith)
  obtain ⟨XM, _, hsize'⟩ := ps_log_budget_of (K + 1) (1 / 4) 0 (by norm_num)
  refine ⟨max 4 C, (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left ..), ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop XR, eventually_ge_atTop XL,
    eventually_ge_atTop XN, eventually_ge_atTop XM,
    set_spectrum_budgets hr (by linarith : 2 * r ≤ a) hρ hs] with X hX hXR hXL hXN hXM hb
  intro chart A b η hη hA hAcard hηpow hfamily hbox hshort
  let S : Set Torus := {α | (X : ℝ)^ρ ≤ chart.height α} ∩ setSpectrum A η
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (L15.farey_height_measurable chart.toFareyChart)).inter
      (Endpoint.measurableSet_setSpectrum A η)
  obtain ⟨hvol, hmoment⟩ := hb chart A hη hA hAcard hηpow
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hbudget : (∫ y in liftCircleSet S, ‖boxSum X b y‖^2) ≤ (max 4 C) * x X^(1 - 3 * r / 4) := by
    by_cases hlong : x X ^ ((1 - a) / 2 + r) < max b.left b.right
    · have h := largeSide_integral_lift_le (show 1 ≤ X by omega) chart.toFareyChart hS hr.le
        (continuous_boxSum X b) hvol hmoment (fun y hy ↦ ?_)
      · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      · have hy' : (y : Torus) ∈ S := hy.2
        exact hlarge X hXL b y (upstreamWideArc chart y) hfamily hbox hlong
          (upstreamWideArc_wide chart y) (by
            rw [upstreamWideArc_height]
            exact hy'.1)
    · have hK₀ : 0 ≤ K + 1 := by linarith
      have hk₁ : K + 1 ≤ x X^(σ / 2) := by simpa [abs_of_nonneg hK₀] using hsize X hXN
      have hk₂ : K + 1 ≤ x X^(1 / 4 : ℝ) := by simpa [abs_of_nonneg hK₀] using hsize' X hXM
      obtain ⟨_, hsides⟩ := retainedSides_of_cutoff hx hK hbox hr.le ha hσ hk₁ hk₂ hshort
        (le_of_not_gt hlong)
      obtain ⟨U, hU, hd, hUnion, hc, hM⟩ := liftCircleSet_wideCharts hX chart hS
        (R := (X : ℝ)^ρ) (fun _ hα ↦ hα.1)
      have hvol' : (volume (liftCircleSet S)).toReal ≤ x X ^ (r / 4 - a) :=
        (realMeasure_liftCircleSet hS).le.trans hvol
      have hM' : (∑ i : wideCentres X, ∫ y in U i, (x X / chartHeight X i.val.1 (y - centre i.val))^2) ≤
          8 * x X^(1 - r) := by
        change (∑ i : wideCentres X, ∫ y in U i, ((X : ℝ) / chartHeight X i.val.1 (y - centre i.val))^2) ≤ _
        rw [hM]
        exact hmoment.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
      have hs := hretained X hXR b (liftCircleSet S) (x X ^ ρ) U hfamily hbox hsides hshort
        Set.inter_subset_left hU hd hUnion hc hvol' hM'
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  unfold L15.squareIntegral
  change (∫ α in S, ‖circleBoxSum X b α‖^2 ∂haar) ≤ _
  have hmeas : Measurable (fun α ↦ ‖circleBoxSum X b α‖ ^ (2 : ℕ)) :=
    (continuous_circleBoxSum X b).norm.measurable.pow_const 2
  rw [← integral_liftCircleSet hS hmeas]
  refine (setIntegral_congr_fun (measurableSet_liftCircleSet hS) (g := fun y ↦ ‖boxSum X b y‖^2)
    (fun y hy ↦ by rw [circleBoxSum_coe X b hy.1])).le.trans hbudget

#print axioms continuous_circleBoxSum
#print axioms ds6_box_set_spectrum_continuous

/-- The DS6 box estimate on the narrow probability spectrum. -/
theorem ds6_box_probability_spectrum (H : DirichletLZerosOnLine) {a t σ₀ r s K B : ℝ}
    {family : ℕ → Set TwoSmoothBox} (hr : 0 < r) (hr' : r < 1 / 400)
    (ha : 2000 * r ≤ a) (ha' : a < 1 / 6) (hσ₀ : 2000 * r ≤ σ₀)
    (hρ : 2 * r ≤ 1 / 120) (hs : 0 ≤ s) (hsr : 2 * s < r / 4)
    (hat : a + 2 * s < t) (hK : 1 ≤ K) (hB : 1 ≤ B) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart X) (b : TwoSmoothBox)
        (p : ProbabilityWeight) {η : ℝ},
        p.HasSpanAtMost ((X : ℝ) * logScale X^B) → p.squareMass ≤ (X : ℝ)^(-t) →
        0 < η → η⁻¹ ≤ (X : ℝ)^s * logScale X^B → η ≤ 1 →
        b ∈ family X → FixedBox X b K → b.short ≤ (X : ℝ)^(1 / 8 + a / 4 - σ₀) →
        L15.squareIntegral (S' p η (1 / 60) narrow.toFareyChart) (circleBoxSum X b) ≤
          C * (X : ℝ)^(1 - (3 * r / 4 - s) / 2) := by
  obtain ⟨C, hC, hset⟩ := ds6_box_set_spectrum_continuous H (s := r / 4) hr hr' ha ha' hσ₀ hρ le_rfl hK hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hset, variableThreshold_wideSet_to_narrowProbability hB hs
    (by linarith) hat (by linarith : s < 3 * r / 4) hsr] with X hset' htransfer
  intro narrow wide b p η hspan hmass hη hηlo hηhi hb hfix hshort
  have hLp : MemLp (circleBoxSum X b) 2 haar :=
    (continuous_circleBoxSum X b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply htransfer narrow wide p η hspan hmass hη hηlo hηhi (circleBoxSum X b) hLp C hC.le
  exact fun A ζ hAc hAs hζ hζpow ↦ hset' wide A b hζ hAs hAc hζpow hb hfix hshort

/-- The same box at a frozen prefix, with the factor from the residue classes. -/
theorem ds6_box_prefix_probability_spectrum (H : DirichletLZerosOnLine) {a t σ₀ ρ' r s K B : ℝ}
    {family : ℕ → Set TwoSmoothBox} (hr : 0 < r) (hr' : r < 1 / 400)
    (ha : 2000 * r ≤ a) (ha' : a < 1 / 6) (hσ₀ : 2000 * r ≤ σ₀)
    (hρ' : 2 * r ≤ ρ') (hs : 0 ≤ s) (hsr : 2 * s < r / 4)
    (hat : a + 2 * s < t) (hK : 1 ≤ K) (hB : 1 ≤ B) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ {X m : ℕ}, 0 < m → X ≤ m * Y → ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart Y)
        (b : TwoSmoothBox) (p : ProbabilityWeight) (η ρ S₀ : ℝ),
        p.HasSpanAtMost S₀ → S₀ / (m : ℝ) + 1 ≤ (Y : ℝ) * logScale Y^B →
        (4 * (m : ℝ) / η)^2 * p.squareMass ≤ (Y : ℝ)^(-t) →
        0 < η → (η / 2)⁻¹ ≤ (Y : ℝ)^s * logScale Y^B → η ≤ 1 →
        2 * ((m : ℝ) * (Y : ℝ)^ρ') < Nat.sqrt X → (m : ℝ) * (Y : ℝ)^ρ' < (X : ℝ)^ρ →
        b ∈ family Y → FixedBox Y b K → b.short ≤ (Y : ℝ)^(1 / 8 + a / 4 - σ₀) →
        L15.squareIntegral (S' p η ρ narrow.toFareyChart) (fun α ↦ circleBoxSum Y b (m • α)) ≤
          (m : ℝ) * (C * (Y : ℝ)^(1 - (3 * r / 4 - s) / 2)) := by
  obtain ⟨C, hC, hset⟩ := ds6_box_set_spectrum_continuous H (s := r / 4) hr hr' ha ha' hσ₀ hρ' le_rfl hK hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hset, variableThreshold_prefixSet_to_narrowProbability hB hs
    (by linarith) hat (by linarith : s < 3 * r / 4) hsr] with Y hset' htransfer
  intro X m hm hXY narrow wide b p η ρ S₀ hspan hspanY hmass hη hηlo hηhi hsmall hcut hb hfix hshort
  have hLp : MemLp (circleBoxSum Y b) 2 haar :=
    (continuous_circleBoxSum Y b).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply htransfer hm hXY narrow wide p η ρ ρ' S₀ hspan hspanY hmass hη hηlo hηhi hsmall hcut
    (circleBoxSum Y b) hLp C hC.le
  exact fun A ζ hAc hAs hζ hζpow ↦ hset' wide A b hζ hAs hAc hζpow hb hfix hshort

#print axioms ds6_box_probability_spectrum
#print axioms ds6_box_prefix_probability_spectrum

end GoldbachT12.B1
