import GoldbachB1.PrefixSpectrumScale
import GoldbachT12.Endpoint.GrowthParameters

/-! Uniform logarithmic budgets across the integer scales used by L11. -/

open Filter

namespace GoldbachT12.B1

noncomputable section

theorem prefixScale_logScale_le {X m : ℕ} (hX : 0 < X) (hm : 0 < m) {r : ℝ}
    (hr : r ≤ 1 / 2) (hmr : (m : ℝ) ≤ (X : ℝ) ^ r) :
    logScale X ≤ 2 * logScale (prefixScale X m) := by
  let Y := prefixScale X m
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx : (0 : ℝ) < X := zero_lt_one.trans_le hx₁
  have hy : (0 : ℝ) < Y := by unfold Y prefixScale; positivity
  have hylog := Real.log_le_log (Real.rpow_pos_of_pos hx (1 - r)) (prefixScale_bounds hX hm hmr).2.2
  rw [Real.log_rpow hx] at hylog
  have hu : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx₁
  have hlog : Real.log (X : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - r by linarith) hu
    linarith only [h, hylog]
  unfold logScale
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy.ne']
  linarith only [hlog, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

theorem eventually_prefixSpectrum_logBudget {r C s s' : ℝ} (hr : r ≤ 1 / 2) (hC : 0 ≤ C)
    (hs : 0 ≤ s') (hss : s ≤ (1 - r) * s') :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ r →
      ∀ η S₀ : ℝ, 0 < η → η⁻¹ ≤ (X : ℝ) ^ s * logScale X ^ C → S₀ ≤ (X : ℝ) * logScale X ^ C →
        let Y := prefixScale X m
        S₀ / (m : ℝ) + 1 ≤ (Y : ℝ) * logScale Y ^ (C + 1) ∧
          (η / 2)⁻¹ ≤ (Y : ℝ) ^ s' * logScale Y ^ (C + 1) := by
  filter_upwards [Endpoint.tendsto_logScale.eventually_ge_atTop (4 * ((2 : ℝ) ^ C + 1)),
    eventually_ge_atTop (1 : ℕ)] with X hL hX
  intro m hm hmr η S₀ hη hηpow hS
  let Y := prefixScale X m
  let L := logScale (Y : ℝ)
  let A := (2 : ℝ) ^ C
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hy : 1 ≤ Y := Nat.succ_le_succ (Nat.zero_le ((X - 1) / m))
  have hY : (1 : ℝ) ≤ Y := Nat.one_le_cast.mpr hy
  have hLp : 0 < L := zero_lt_one.trans_le (logScale_one_le hy)
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hXLY : logScale X ≤ 2 * L := prefixScale_logScale_le (by omega) hm hr hmr
  have hlarge : 2 * (A + 1) ≤ L := by dsimp only [A, L] at hL hXLY ⊢; linarith only [hL, hXLY]
  have hbig : logScale X ^ C ≤ A * L ^ C := by
    exact (Real.rpow_le_rpow (zero_le_one.trans (logScale_one_le hX)) hXLY hC).trans_eq
      (Real.mul_rpow (by norm_num) hLp.le)
  have hpow : (X : ℝ) ^ s ≤ (Y : ℝ) ^ s' := calc
    _ ≤ (X : ℝ) ^ ((1 - r) * s') := Real.rpow_le_rpow_of_exponent_le hx₁ hss
    _ = ((X : ℝ) ^ (1 - r)) ^ s' := Real.rpow_mul (Nat.cast_nonneg _) _ _
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (prefixScale_bounds (by omega) hm hmr).2.2 hs
  have hXm : (X : ℝ) / m ≤ Y := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by
    have h : (X : ℝ) ≤ ((m * Y : ℕ) : ℝ) := Nat.cast_le.mpr (prefixScale_bounds (by omega) hm hmr).1
    simpa only [Nat.cast_mul, mul_comm] using h)
  have hspan : S₀ / (m : ℝ) ≤ (Y : ℝ) * (A * L ^ C) := calc
    _ ≤ ((X : ℝ) * logScale X ^ C) / m := div_le_div_of_nonneg_right hS (Nat.cast_nonneg _)
    _ = ((X : ℝ) / m) * logScale X ^ C := by ring
    _ ≤ _ := mul_le_mul hXm hbig (Real.rpow_nonneg (zero_le_one.trans (logScale_one_le hX)) _) (by positivity)
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow (logScale_one_le hy) hC
  have hone : 1 ≤ (Y : ℝ) * L ^ C := hY.trans (le_mul_of_one_le_right (by positivity) hLC)
  have hLCadd : L ^ (C + 1) = L ^ C * L := by rw [Real.rpow_add hLp, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · change S₀ / (m : ℝ) + 1 ≤ (Y : ℝ) * L ^ (C + 1)
    rw [hLCadd]
    calc
      _ ≤ (Y : ℝ) * (A * L ^ C) + (Y : ℝ) * L ^ C := add_le_add hspan hone
      _ = ((Y : ℝ) * L ^ C) * (A + 1) := by ring
      _ ≤ ((Y : ℝ) * L ^ C) * L := mul_le_mul_of_nonneg_left (by linarith only [hlarge, hA]) (by positivity)
      _ = _ := by ring
  · change (η / 2)⁻¹ ≤ (Y : ℝ) ^ s' * L ^ (C + 1)
    rw [hLCadd, inv_div, div_eq_mul_inv]
    have hLX : 0 ≤ logScale X ^ C := Real.rpow_nonneg (zero_le_one.trans (logScale_one_le hX)) _
    have hYs : 0 ≤ (Y : ℝ) ^ s' := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlim := (mul_le_mul_of_nonneg_left hηpow (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hpow hbig hLX hYs) (by norm_num))
    calc
      _ ≤ 2 * ((Y : ℝ) ^ s' * (A * L ^ C)) := hlim
      _ = ((Y : ℝ) ^ s' * L ^ C) * (2 * A) := by ring
      _ ≤ ((Y : ℝ) ^ s' * L ^ C) * L := mul_le_mul_of_nonneg_left (by linarith only [hlarge]) (by positivity)
      _ = _ := by ring

#print axioms prefixScale_logScale_le
#print axioms eventually_prefixSpectrum_logBudget

end

end GoldbachT12.B1
