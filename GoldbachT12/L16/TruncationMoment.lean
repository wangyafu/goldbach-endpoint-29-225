import GoldbachT12.L16.PrimeMoments
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arbitrarily strong logarithmic savings from the binomial truncation. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

def sieveErrorMajorant (z : ℝ) (K n : ℕ) : ℕ := (smallPrimeFactors z n).card.choose (K+1)

theorem sieveErrorMajorant_mono {z : ℝ} {K n v : ℕ} (hn : n ≠ 0) (hd : v ∣ n) :
    sieveErrorMajorant z K v ≤ sieveErrorMajorant z K n := by
  unfold sieveErrorMajorant
  apply Nat.choose_le_choose _
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp', hpz⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd hn hp', hpz⟩

private theorem choose_exponential_norm (m K a : ℕ) (ha : 0 < a) :
    (2:ℝ)^(a*(K+1)) * (m.choose (K+1) : ℝ)^a ≤ ((4:ℝ)^a)^m := by
  by_cases h : K+1 ≤ m
  · have hh : (2:ℝ)^(K+1) * (m.choose (K+1) : ℝ) ≤ (4:ℝ)^m := by
      calc
        _ ≤ (2:ℝ)^m * (2:ℝ)^m := mul_le_mul
          (pow_le_pow_right₀ (by norm_num) h) (by exact_mod_cast Nat.choose_le_two_pow m (K+1))
          (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num
    rw [Nat.mul_comm a (K+1), pow_mul, ← mul_pow, ← pow_mul,
      Nat.mul_comm a m, pow_mul (4:ℝ) m a]
    exact pow_le_pow_left₀ (by positivity) hh _
  · have hz := Nat.choose_eq_zero_of_lt (not_le.mp h)
    rw [hz, Nat.cast_zero, zero_pow ha.ne', mul_zero]
    positivity

theorem sieveError_scaled_moment (X K a : ℕ) {z : ℝ} (ha : 0 < a) (hz : 2 ≤ z) :
    (2:ℝ)^(a*(K+1)) * (∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z K n : ℝ)^a) ≤
      (X : ℝ) * Real.exp (((4:ℝ)^a - 1) * (1 + Real.log z)) := by
  rw [Finset.mul_sum]
  have hc : 0 ≤ (4:ℝ)^a - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, ((4:ℝ)^a)^(smallPrimeFactors z n).card :=
      Finset.sum_le_sum (fun n _ ↦ choose_exponential_norm (smallPrimeFactors z n).card K a ha)
    _ ≤ _ := by
      simpa only [add_sub_cancel] using smallPrime_exponentialMoment_le (X := X) hz hc

theorem sieveError_log_moment (X K a : ℕ) {z L D B : ℝ} (ha : 0 < a)
    (hz : 2 ≤ z) (hL : 1 < L) (hzL : z ≤ L^D)
    (hK : ((4:ℝ)^a - 1) * (1 + D * Real.log L) + B * Real.log L ≤
      (K + 1 : ℝ) * Real.log 2) :
    ∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z K n : ℝ)^a ≤ (X : ℝ) * L^(-B) := by
  have hq : (0:ℝ) < (2:ℝ)^(a*(K+1)) := by positivity
  apply (le_of_mul_le_mul_left (a := (2:ℝ)^(a*(K+1))) ?_ hq)
  refine (sieveError_scaled_moment X K a ha hz).trans ?_
  have hlog : Real.log z ≤ D * Real.log L := by
    have h := Real.log_le_log (by linarith : 0 < z) hzL
    rwa [Real.log_rpow (by linarith : 0 < L)] at h
  have hc : 0 ≤ (4:ℝ)^a - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  have hh : (K+1 : ℝ) * Real.log 2 ≤ ((a*(K+1) : ℕ) : ℝ) * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact_mod_cast Nat.le_mul_of_pos_left (K+1) ha
  have hExp : ((4:ℝ)^a - 1) * (1 + Real.log z) ≤
      ((a*(K+1) : ℕ) : ℝ) * Real.log 2 + Real.log L * (-B) := by
    linarith only [hK, hh, mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) hc]
  calc
    _ ≤ (X : ℝ) * Real.exp (((a*(K+1) : ℕ) : ℝ) * Real.log 2 + Real.log L * (-B)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_def_of_pos (by linarith : 0 < L)]
      ring

theorem sieveError_log_cutoff {a : ℕ} (ha : 0 < a) {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) {L z : ℝ}, Real.exp 1 ≤ L → 2 ≤ z → z ≤ L^D →
      ∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z ⌈C * Real.log L⌉₊ n : ℝ)^a ≤
        (X : ℝ) * L^(-B) := by
  let H := (4:ℝ)^a - 1
  have hH : 0 ≤ H := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  let C := (H * (1+D) + B + 1) / Real.log 2
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hC : 0 < C := by positivity
  refine ⟨C,hC,fun X L z hL hz hzL ↦ ?_⟩
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le hL
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (zero_lt_one.trans hL1)).2 hL
  refine sieveError_log_moment X _ a ha hz hL1 hzL ?_
  change H * (1 + D * Real.log L) + B * Real.log L ≤ _
  calc
    _ ≤ H * ((1+D) * Real.log L) + B * Real.log L := by
      apply add_le_add_left (mul_le_mul_of_nonneg_left ?_ hH)
      nlinarith only [hlog]
    _ ≤ (C * Real.log L) * Real.log 2 := by
      have he : C * Real.log 2 = H*(1+D) + B + 1 := div_mul_cancel₀ _ hlog2.ne'
      rw [mul_right_comm, he]
      nlinarith only [hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (by linarith)) hlog2.le

#print axioms sieveErrorMajorant_mono
#print axioms sieveError_scaled_moment
#print axioms sieveError_log_moment
#print axioms sieveError_log_cutoff

end
end GoldbachT12.L16
