import GoldbachT12.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Logarithmic scale estimates used in the elementary bounds. -/

open Filter

namespace GoldbachT12

theorem logScale_one_le {Y : ℕ} (hY : 1 ≤ Y) : 1 ≤ logScale Y := by
  have h : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  unfold logScale
  linarith [Real.log_nonneg (show 1 ≤ 2 * (Y : ℝ) by linarith)]

theorem logScale_power_bound {r e η : ℝ} (hr : 0 ≤ r) (he : 0 < e) (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, logScale Y ^ r ≤ η * (Y : ℝ) ^ e := by
  have hp : 0 < (3 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have hreal : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ r‖ ≤ η / (3 : ℝ)^r * ‖x ^ e‖ :=
    (isLittleO_log_rpow_rpow_atTop r he).bound (div_pos hη hp)
  have hlog : ∀ᶠ Y : ℕ in atTop, ‖Real.log (Y : ℝ) ^ r‖ ≤ η / (3 : ℝ)^r * ‖(Y : ℝ) ^ e‖ :=
    tendsto_natCast_atTop_atTop.eventually hreal
  have hx : ∀ᶠ Y : ℕ in atTop, Real.exp 1 ≤ (Y : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlog, hx] with Y hy hY
  have hY0 : 0 < (Y : ℝ) := (Real.exp_pos _).trans_le hY
  have hL : 1 ≤ Real.log (Y : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hY
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h2nonneg := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  calc
    logScale Y ^ r ≤ (3 * Real.log (Y : ℝ)) ^ r := by
      apply Real.rpow_le_rpow _ _ hr
      · rw [logScale, Real.log_mul (by norm_num) hY0.ne']; linarith
      · rw [logScale, Real.log_mul (by norm_num) hY0.ne']; linarith
    _ = (3 : ℝ)^r * Real.log (Y : ℝ) ^ r := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ (3 : ℝ)^r * (η / (3 : ℝ)^r * (Y : ℝ)^e) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (Y : ℝ)) _),
        abs_of_nonneg (Real.rpow_nonneg hY0.le _)] using hy
    _ = _ := by field_simp

#print axioms logScale_power_bound

end GoldbachT12
