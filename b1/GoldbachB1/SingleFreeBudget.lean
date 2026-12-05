import GoldbachB1.SingleFreePrefix
import GoldbachT12.L15.PrimeDivisors
import Goldbach.PowerSavingElementary

/-! The one-cofactor prefix weights have a uniform multiplier budget. -/

open Finset Filter Goldbach
open scoped ArithmeticFunction.Moebius

namespace GoldbachT12.B1

noncomputable section

theorem singleFreeWeight_norm_le {k : ℕ} (z H : ℝ) (Z : ℕ) (scale : ℂ) (m d : ℕ) :
    ‖singleFreeWeight (k := k) z H Z scale m d‖ ≤ ‖scale‖ := by
  unfold singleFreeWeight
  split_ifs
  · have hPhi : ‖(srPhi Z d : ℂ)‖ ≤ 1 := by
      unfold srPhi
      split_ifs <;> simp
    have hMu : ‖singlePrefixFactor z H (m / d)‖ ≤ 1 := by
      unfold singlePrefixFactor
      split_ifs
      · rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m / d)
      · simp
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hPhi (norm_nonneg _) hMu)
  · simpa using norm_nonneg scale

theorem eventually_singleFreeWeight_budget {k : ℕ} (scale : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ᶠ X : ℕ in atTop, ‖scale X‖ ≤ A * logScale X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ Icc 1 (Y X), ∀ (z H : ℝ) (Z : ℕ),
      (∑ d ∈ m.divisors, ‖singleFreeWeight (k := k) z H Z (scale X) m d‖) ≤ x X ^ ε := by
  obtain ⟨D, hD, hdiv⟩ := L15.divisor_count_subpower (ε / 2) (half_pos hε)
  let C := D * (2 : ℝ) ^ (ε / 2) * A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of C (ε / 2) 1 (half_pos hε)
  filter_upwards [hscale, eventually_ge_atTop Xl, eventually_ge_atTop (1 : ℕ)] with X hsc hXl hX
  intro m hm z H Z
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hB : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (show m ≤ 2 * X from (mem_Icc.mp hm).2)
  have hmB : (m : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hB (half_pos hε).le).trans_eq (Real.mul_rpow (by norm_num) hx.le)
  have hbound : (m.divisors.card : ℝ) ≤ D * ((2 : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2)) :=
    (hdiv m (Nat.ne_of_gt (mem_Icc.mp hm).1)).trans (mul_le_mul_of_nonneg_left hmB hD.le)
  have hL : 0 ≤ logScale X := zero_le_one.trans (logScale_one_le hX)
  have hlog : C * logScale X ≤ (X : ℝ) ^ (ε / 2) :=
    by simpa only [abs_of_nonneg hC, pow_one, L, x, logScale] using hl X hXl
  calc
    _ ≤ ∑ _d ∈ m.divisors, ‖scale X‖ := sum_le_sum fun _ _ ↦ singleFreeWeight_norm_le z H Z _ _ _
    _ = (m.divisors.card : ℝ) * ‖scale X‖ := by simp [nsmul_eq_mul]
    _ ≤ (D * ((2 : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2))) * (A * logScale X) :=
      mul_le_mul hbound hsc (norm_nonneg _) (by positivity)
    _ = (X : ℝ) ^ (ε / 2) * (C * logScale X) := by dsimp only [C]; ring
    _ ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by change _ = (X : ℝ) ^ ε; rw [← Real.rpow_add hx, add_halves]

#print axioms singleFreeWeight_norm_le
#print axioms eventually_singleFreeWeight_budget

end

end GoldbachT12.B1
