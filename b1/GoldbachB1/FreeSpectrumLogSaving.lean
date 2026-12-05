import GoldbachB1.ContinuousTypeI

/-! Absorb the coefficient and dyadic losses into a strict power saving. -/

open Filter Goldbach

namespace GoldbachT12.B1

theorem eventually_powerBound_log_saving {C δ B : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      C * logScale X ^ d * x X ^ (1 - δ) ≤ x X * logScale X ^ (-B) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (B + (d : ℝ))
  obtain ⟨N, _, hN⟩ := ps_log_budget_of C δ k hδ
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with X hN' hX
  let L := logScale X
  have hL := logScale_one_le hX
  have hLp := zero_lt_one.trans_le hL
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hbudget : C * L ^ (B + (d : ℝ)) ≤ x X ^ δ := by
    calc
      _ ≤ C * L ^ k := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hk) hC
      _ ≤ _ := by simpa only [abs_of_nonneg hC, Goldbach.L, L, logScale, x] using hN X hN'
  have he : L ^ (B + (d : ℝ)) * L ^ (-B) = L ^ d := by
    rw [← Real.rpow_add hLp, show (B + (d : ℝ)) + (-B) = (d : ℝ) by ring, Real.rpow_natCast]
  calc
    _ = (C * L ^ (B + (d : ℝ))) * (x X ^ (1 - δ) * L ^ (-B)) := by
      rw [← he]
      ring
    _ ≤ x X ^ δ * (x X ^ (1 - δ) * L ^ (-B)) := mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hx, show δ + (1 - δ) = 1 by ring, Real.rpow_one]

#print axioms eventually_powerBound_log_saving

end GoldbachT12.B1
