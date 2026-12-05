import GoldbachT12.L16.DyadicDecomposition
import Mathlib.NumberTheory.Chebyshev

/-! Prime reciprocal bounds by dyadic summation of Chebyshev's elementary bound. -/

open scoped BigOperators

namespace GoldbachT12.L22

open L16

noncomputable section

private def primeBand (z : ℝ) (j : ℕ) : Finset ℕ :=
  (primesBelow z).filter (fun p ↦ Nat.log 2 p = j)

private theorem sum_bands (z : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ primesBelow z, f p) = ∑ j ∈ Finset.Ioc 0 (Nat.log 2 ⌊z⌋₊), ∑ p ∈ primeBand z j, f p := by
  symm
  refine Finset.sum_fiberwise_of_maps_to (s := primesBelow z) (t := Finset.Ioc 0 (Nat.log 2 ⌊z⌋₊)) ?_ _
  intro p hp
  obtain ⟨hprime,hpz⟩ := mem_primesBelow.mp hp
  have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ p by simpa using hprime.two_le)
  exact Finset.mem_Ioc.mpr ⟨h1,Nat.log_monotone (Nat.le_floor hpz.le)⟩

private theorem sum_band_theta (z : ℝ) (j : ℕ) :
    ∑ p ∈ primeBand z j, Real.log p ≤ Real.log 4 * (2*(2:ℝ)^j) := by
  have hs : primeBand z j ⊆ Nat.primesLE (2*(2^j)) := by
    intro p hp
    obtain ⟨hZ,hj⟩ := Finset.mem_filter.mp hp
    have hprime := (mem_primesBelow.mp hZ).1
    have h := (dyadicScale_bounds hprime.pos).2.le
    rw [dyadicScale,hj] at h
    exact Nat.mem_primesLE.mpr ⟨h,hprime⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ ↦ Real.log_nonneg ?_)).trans ?_
  · exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
  · rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact_mod_cast Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((2*(2^j) : ℕ):ℝ) by positivity)

private theorem band_log_reciprocal_le (z : ℝ) (j : ℕ) :
    ∑ p ∈ primeBand z j, Real.log p / (p:ℝ) ≤ 2 * Real.log 4 := by
  calc
    _ ≤ ∑ p ∈ primeBand z j, Real.log p / (2:ℝ)^j := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      have hprime := (mem_primesBelow.mp hp).1
      have h := (dyadicScale_bounds hprime.pos).1
      rw [dyadicScale,hj] at h
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)
        (by exact_mod_cast h)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right (sum_band_theta z j) (by positivity)).trans_eq ?_
      field_simp

private theorem band_reciprocal_le (z : ℝ) {j : ℕ} (hj : 0 < j) :
    ∑ p ∈ primeBand z j, (p:ℝ)⁻¹ ≤ 4*(j:ℝ)⁻¹ := by
  have hj' : 0 < (j:ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hj) (Real.log_pos (by norm_num))
  calc
    _ ≤ ∑ p ∈ primeBand z j, (Real.log p / (p:ℝ)) / ((j:ℝ)*Real.log 2) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
      have hprime := (mem_primesBelow.mp hp).1
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have h := (dyadicScale_bounds hprime.pos).1
      rw [dyadicScale,hp'] at h
      have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) j)
        (show (2:ℝ)^j ≤ p by exact_mod_cast h)
      rw [Real.log_pow] at hlog
      rw [le_div_iff₀ hj', div_eq_mul_inv, mul_comm ((p:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hp0.le)
    _ ≤ (2*Real.log 4) / ((j:ℝ)*Real.log 2) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (band_log_reciprocal_le z j) hj'.le
    _ = _ := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      field_simp [(Real.log_pos (show (1:ℝ)<2 by norm_num)).ne']
      ring

private theorem log_two_mul_dyadic_le {z : ℝ} (hz : 2 ≤ z) :
    (Nat.log 2 ⌊z⌋₊ : ℝ)*Real.log 2 ≤ Real.log z := by
  let n := ⌊z⌋₊
  have hn : n ≠ 0 := fun h ↦ by
    have hh : 2 ≤ n := Nat.le_floor hz
    omega
  have hp : ((2:ℕ)^(Nat.log 2 n) : ℕ) ≤ n := Nat.pow_log_le_self _ hn
  have hf : ((n:ℕ):ℝ) ≤ z := Nat.floor_le (by linarith)
  have hh := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) (Nat.log 2 n))
    ((show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast hp).trans hf)
  rwa [Real.log_pow] at hh

theorem prime_log_reciprocal_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ primesBelow z, Real.log p / (p:ℝ) ≤ 4 * Real.log z := by
  rw [sum_bands]
  refine (Finset.sum_le_sum (fun j _ ↦ band_log_reciprocal_le z j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, show (4:ℝ)=2^2 by norm_num, Real.log_pow]
  norm_num
  linarith only [log_two_mul_dyadic_le hz]

theorem prime_reciprocal_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ primesBelow z, (p:ℝ)⁻¹ ≤ 4*(1+Real.log (1+Real.log z) - Real.log (Real.log 2)) := by
  have hp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let j := Nat.log 2 ⌊z⌋₊
  have hj : 0 < j := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by simpa using (Nat.le_floor hz : 2 ≤ ⌊z⌋₊))
  rw [sum_bands]
  calc
    _ ≤ ∑ j ∈ Finset.Ioc 0 j, 4*(j:ℝ)⁻¹ := Finset.sum_le_sum fun _ hi ↦ band_reciprocal_le z (Finset.mem_Ioc.mp hi).1
    _ = 4*(harmonic j : ℝ) := by rw [← Finset.mul_sum, harmonic_eq_sum_Ioc]
    _ ≤ 4*(1+Real.log j) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log j) (by norm_num)
    _ ≤ _ := by
      have h : (j:ℝ) ≤ (1+Real.log z) / Real.log 2 := (le_div_iff₀ hp).2 (by linarith [log_two_mul_dyadic_le hz])
      have hlog := Real.log_le_log (show (0:ℝ) < j by exact_mod_cast hj) h
      rw [Real.log_div (by linarith [Real.log_nonneg (show 1 ≤ z by linarith)]) hp.ne'] at hlog
      linarith

#print axioms prime_log_reciprocal_le
#print axioms prime_reciprocal_le

end
end GoldbachT12.L22
