import GoldbachB1.AggregatePrimeSchur
import GoldbachT12.Endpoint.LocalEndpoint

/-! Cutoff and error estimates for the scaled Schur bound of a finite sum of branches. -/

open Filter Finset MeasureTheory

namespace GoldbachT12.B1

open Endpoint L15 L16 L22
open private cutoff_diagonal from GoldbachT12.Endpoint.LocalEndpoint

theorem eventually_schurCutoff {C t s : ℝ} (hC : 2 ≤ C) (ht : 0 < t) (hst : s < t) :
    ∀ᶠ X : ℕ in atTop, ∀ {σ : ℝ}, (σ ^ 2)⁻¹ ≤ (X : ℝ) ^ s →
      let z := logScale X ^ (shortSideExponent C + 1) * (σ ^ 2)⁻¹
      z ≤ (roughCutoff X t : ℝ) ∧ (σ ^ 2)⁻¹ * logScale X ^ shortSideExponent C ≤ z / 2 ∧
      (X : ℝ) ^ (-t) * logScale X ^ (-rowThresholdExponent C - 1) ≤
        (4 * (roughCutoff X t : ℝ) * logScale X ^ rowThresholdExponent C)⁻¹ := by
  have hp := logScale_power_bound (r := shortSideExponent C + 1) (e := t - s) (η := 1)
    (by unfold shortSideExponent; linarith) (sub_pos.mpr hst) one_pos
  filter_upwards [hp, eventually_ge_atTop (1 : ℕ), tendsto_logScale.eventually_ge_atTop 2,
    tendsto_logScale.eventually_ge_atTop (4 * ((2 : ℝ) ^ t + 1))] with X hpow hX hL₂ hLdiag
  intro σ hσ
  let L := logScale X
  have hLp := zero_lt_one.trans_le (logScale_one_le hX)
  have hx₀ : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hpow' : L ^ (shortSideExponent C + 1) ≤ (X : ℝ) ^ (t - s) := by
    simpa only [one_mul] using hpow
  refine ⟨?_, ?_, cutoff_diagonal hX ht hLdiag⟩
  · calc
      _ ≤ (X : ℝ) ^ (t - s) * (X : ℝ) ^ s := mul_le_mul hpow' hσ (by positivity) (by positivity)
      _ = (X : ℝ) ^ t := by rw [← Real.rpow_add hx₀, sub_add_cancel]
      _ ≤ (2 * (X : ℝ)) ^ t := Real.rpow_le_rpow hx₀.le (by linarith) ht.le
      _ ≤ _ := Nat.le_ceil _
  · rw [Real.rpow_add hLp, Real.rpow_one, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right hL₂
      (show 0 ≤ (σ ^ 2)⁻¹ * L ^ shortSideExponent C by positivity)
    nlinarith only [h]

theorem aggregateBranchRemainder_square {ι : Type*} {d b : ι → ℕ} (J : Finset ι)
    (branches : (j : ι) → RoughPrimeBranch (d j) (b j)) {X Z : ℕ} {z H C K : ℝ}
    (hL : 2 ≤ logScale X) (hK : 1 ≤ K) (U : Set Torus)
    (hfree : squareIntegral U (fun α ↦ ∑ j ∈ J, finiteTransform X (productFreePart (branches j) z H Z) α) ≤
      X * logScale X ^ (-(C + 6)))
    (herror : squareIntegral Set.univ (fun α ↦ ∑ j ∈ J, finiteTransform X (productError (branches j) z H Z) α) ≤
      X * logScale X ^ (-(C + 6))) :
    squareIntegral U (aggregateBranchRemainder J branches X Z z H) ≤ K * X * logScale X ^ (-C - 4) := by
  let L := logScale X
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hL
  let F := fun α ↦ ∑ j ∈ J, finiteTransform X (productFreePart (branches j) z H Z) α
  let E := fun α ↦ ∑ j ∈ J, finiteTransform X (productError (branches j) z H Z) α
  have hFLp : MemLp F 2 haar :=
    (continuous_finsetSum J fun _ _ ↦ continuous_finiteTransform ..).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hELp : MemLp E 2 haar :=
    (continuous_finsetSum J fun _ _ ↦ continuous_finiteTransform ..).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEU : squareIntegral U E ≤ X * L ^ (-(C + 6)) :=
    (squareIntegral_mono hELp (Set.subset_univ _)).trans herror
  have hLsq : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 2)]
  change squareIntegral U (fun α ↦ F α + E α) ≤ _
  calc
    _ ≤ 2 * (squareIntegral U F + squareIntegral U E) := squareIntegral_add_le U hFLp hELp
    _ ≤ 2 * (X * L ^ (-(C + 6)) + X * L ^ (-(C + 6))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfree hEU) (by norm_num)
    _ = 4 * (X * L ^ (-(C + 6))) := by ring
    _ ≤ L ^ 2 * (X * L ^ (-(C + 6))) := mul_le_mul_of_nonneg_right hLsq (by positivity)
    _ = X * L ^ (-C - 4) := by
      have hp : L ^ 2 * L ^ (-(C + 6)) = L ^ (-C - 4) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLp]
        exact congrArg (fun a : ℝ ↦ L ^ a) (by push_cast; ring)
      rw [mul_left_comm, hp]
    _ ≤ K * X * L ^ (-C - 4) :=
      mul_le_mul_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg X))
        (Real.rpow_nonneg hLp.le _)

#print axioms eventually_schurCutoff
#print axioms aggregateBranchRemainder_square

end GoldbachT12.B1
