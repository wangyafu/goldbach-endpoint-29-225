import GoldbachT12.L16.DivisorMoments
import GoldbachT12.L16.TruncationMoment
import GoldbachT12.L15.Fourier
import GoldbachT12.LogScale
import Mathlib.Analysis.Real.Sqrt

/-! Controlling the Fourier error after replacing rough slots by the truncated sieve. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12.L16

noncomputable section

theorem integral_sq_finite_fourier (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ α : Torus, ‖∑ n ∈ s, w n * phase (n : ℤ) α‖^2 ∂haar) = ∑ n ∈ s, ‖w n‖^2 := by
  apply Complex.ofReal_injective
  have h := (integral_ofReal (𝕜 := ℂ) (μ := haar)
    (f := fun α : Torus ↦ ‖∑ n ∈ s, w n * phase (n : ℤ) α‖^2)).symm
  change ((∫ α : Torus, ‖∑ n ∈ s, w n * phase (n : ℤ) α‖^2 ∂haar : ℝ) : ℂ) =
    ∫ α : Torus, ((‖∑ n ∈ s, w n * phase (n : ℤ) α‖^2 : ℝ) : ℂ) ∂haar at h
  rw [h]
  simp only [L15.norm_sum_phase_sq, Complex.ofReal_sum]
  have hi (n m : ℕ) : Integrable (fun α : Torus ↦ (w n * conj (w m)) *
      phase ((n : ℤ) - m) α) haar :=
    (continuous_const.mul (L15.continuous_phase _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun m _ ↦ hi n m))]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (fun m _ ↦ hi n m)]
  simp only [integral_const_mul, L15.integral_phase, sub_eq_zero, Nat.cast_inj, mul_ite, mul_zero]
  rw [Finset.sum_eq_single_of_mem n hn (fun m _ hm ↦ by simp [Ne.symm hm])]
  simp only [if_true, mul_one, Complex.ofReal_pow, Complex.mul_conj']

private theorem product_perturbation {A : ℝ} (hA : 1 ≤ A) (a e : ℕ → ℂ) (b : ℕ)
    (ha : ∀ i < b, ‖a i‖ ≤ 1) (he : ∀ i < b, ‖e i‖ ≤ A) :
    ‖(∏ i ∈ Finset.range b, (a i + e i)) - ∏ i ∈ Finset.range b, a i‖ ≤
      ((2:ℝ)^b-1) * A^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    let P := ∏ i ∈ Finset.range b, (a i + e i)
    let Q := ∏ i ∈ Finset.range b, a i
    have hB := ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ he i (Nat.lt_succ_of_lt hi))
    have hp : ‖P‖ ≤ ((2:ℝ)*A)^b := by
      calc
        ‖P‖ = ∏ i ∈ Finset.range b, ‖a i + e i‖ := by simp [P, norm_prod]
        _ ≤ ∏ _i ∈ Finset.range b, (2:ℝ)*A := by
          refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
          have hi' := Nat.lt_succ_of_lt (Finset.mem_range.mp hi)
          exact (norm_add_le (a i) (e i)).trans (by linarith only [ha i hi', he i hi', hA])
        _ = _ := by simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    change ‖P * (a b + e b) - Q * a b‖ ≤ _
    rw [show P * (a b + e b) - Q * a b = (P - Q) * a b + P * e b by ring]
    have hC : 0 ≤ (2:ℝ)^b - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    calc
      _ ≤ ‖P-Q‖ * ‖a b‖ + ‖P‖ * ‖e b‖ := by
        simpa only [norm_mul] using norm_add_le ((P-Q) * a b) (P * e b)
      _ ≤ ((2:ℝ)^b-1) * A^b * 1 + ((2:ℝ)*A)^b * A :=
        add_le_add (mul_le_mul hB (ha b (Nat.lt_succ_self b)) (norm_nonneg _) (by positivity))
          (mul_le_mul hp (he b (Nat.lt_succ_self b)) (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        rw [mul_one, mul_pow, pow_succ (2:ℝ), pow_succ A]
        nlinarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ ((2:ℝ)^b-1)*A^b by positivity)]

theorem sieve_product_error_of_bound (z : ℝ) (U : ℕ → ℤ) (B b : ℕ) (v : ℕ → ℕ)
    (hB : ∀ i < b, |U (v i) - roughIndicator z (v i)| ≤ (B : ℤ)) :
    ‖(∏ i ∈ Finset.range b, (U (v i) : ℂ)) -
      ∏ i ∈ Finset.range b, (roughIndicator z (v i) : ℂ)‖ ≤
        ((2:ℝ)^b-1) * (B : ℝ)^b := by
  let a (i : ℕ) : ℂ := roughIndicator z (v i)
  let e (i : ℕ) : ℂ := (U (v i) : ℂ) - a i
  have he (i : ℕ) (hi : i < b) : ‖e i‖ ≤ (B : ℝ) := by
    dsimp only [e, a]
    rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast hB i hi
  have hne : ∀ i, a i + e i = (U (v i) : ℂ) := fun i ↦ by simp [e]
  by_cases h : B = 0
  · have hzero (i : ℕ) (hi : i ∈ Finset.range b) : e i = 0 := by
      have hh := he i (Finset.mem_range.mp hi)
      rw [h, Nat.cast_zero, norm_le_zero_iff] at hh
      exact hh
    have hprod : (∏ i ∈ Finset.range b, (U (v i) : ℂ)) =
        ∏ i ∈ Finset.range b, a i := Finset.prod_congr rfl fun i hi ↦ by rw [← hne, hzero i hi, add_zero]
    change ‖(∏ i ∈ Finset.range b, (U (v i) : ℂ)) - ∏ i ∈ Finset.range b, a i‖ ≤ _
    rw [hprod, sub_self, norm_zero]
    exact mul_nonneg (sub_nonneg.mpr <| one_le_pow₀ (by norm_num)) (by positivity)
  · have hA : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have ha : ∀ i < b, ‖a i‖ ≤ 1 := by
      intro i _
      unfold a roughIndicator
      split <;> simp
    simpa only [hne, a] using product_perturbation hA a e b ha he

/-- The binomial cutoff majorizes every slot perturbation for a fixed output. -/
theorem sieve_product_error {n : ℕ} (hn : n ≠ 0) (z : ℝ) (K b : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < b, v i ∣ n) :
    ‖(∏ i ∈ Finset.range b, (truncatedSieve z K (v i) : ℂ)) -
      ∏ i ∈ Finset.range b, (roughIndicator z (v i) : ℂ)‖ ≤
        ((2:ℝ)^b-1) * (sieveErrorMajorant z K n : ℝ)^b := by
  refine sieve_product_error_of_bound _ _ _ _ _ fun i hi ↦ ?_
  have hvi : v i ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hv i hi))
  exact (truncated_sieve_error hvi z K).trans
    (by exact_mod_cast sieveErrorMajorant_mono hn (hv i hi) (z := z) (K := K))

/-- Multiplying the per-factor perturbation by any fixed divisor-bounded decomposition. -/
theorem sieve_fourier_L2_error_of_bound (X b d : ℕ) {z A : ℝ} {ι : Type*} (U : ℕ → ℤ) (B : ℕ → ℕ)
    (hX : 0 < X) (hA : 0 ≤ A) (I : ℕ → Finset ι) (v : ℕ → ι → ℕ → ℕ)
    (c : ℕ → ι → ℂ) (hcount : ∀ n, (I n).card ≤ n.divisors.card^d)
    (hc : ∀ n, ∀ j ∈ I n, ‖c n j‖ ≤ A)
    (hv : ∀ n ≠ 0, ∀ j ∈ I n, ∀ i < b, |U (v n j i) - roughIndicator z (v n j i)| ≤ (B n : ℤ)) :
    (∫ α : Torus, ‖∑ n ∈ Finset.Ioc 0 X,
      (∑ j ∈ I n, c n j * ((∏ i ∈ Finset.range b, (U (v n j i) : ℂ)) -
        ∏ i ∈ Finset.range b, (roughIndicator z (v n j i) : ℂ))) * phase (n : ℤ) α‖^2 ∂haar) ≤
      (A * ((2:ℝ)^b-1))^2 *
        Real.sqrt ((X : ℝ) * (1 + Real.log X)^(2^(4*d)-1)) *
        Real.sqrt (∑ n ∈ Finset.Ioc 0 X, (B n : ℝ)^(4*b)) := by
  rw [integral_sq_finite_fourier]
  let C := A * ((2:ℝ)^b-1)
  have hC : 0 ≤ C := mul_nonneg hA (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hpt (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) :
      ‖∑ j ∈ I n, c n j * ((∏ i ∈ Finset.range b, (U (v n j i) : ℂ)) -
        ∏ i ∈ Finset.range b, (roughIndicator z (v n j i) : ℂ))‖ ≤
        C * (n.divisors.card : ℝ)^d * (B n : ℝ)^b := by
    have hcount' : ((I n).card : ℝ) ≤ (n.divisors.card : ℝ)^d := by exact_mod_cast hcount n
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ I n, C * (B n : ℝ)^b := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_mul]
        dsimp only [C]
        rw [mul_assoc]
        exact mul_le_mul (hc n j hj) (sieve_product_error_of_bound z U (B n) b
          (v n j) (hv n (Finset.mem_Ioc.mp hn).1.ne' j hj)) (norm_nonneg _) hA
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc ((I n).card : ℝ), mul_comm ((I n).card : ℝ) C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' hC) (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, C^2 * ((n.divisors.card : ℝ)^(2*d) *
        (B n : ℝ)^(2*b)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm 2, mul_assoc] using
        pow_le_pow_left₀ (norm_nonneg _) (hpt n hn) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ioc 0 X)
        (fun n ↦ (n.divisors.card : ℝ)^(2*d)) (fun n ↦ (B n : ℝ)^(2*b))).trans ?_
      simp only [← pow_mul, show ∀ k : ℕ, 2*k*2 = 4*k by omega]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (divisor_moment (4*d) X hX)) (Real.sqrt_nonneg _)

theorem sieve_fourier_L2_error (X K b d : ℕ) {z A : ℝ} {ι : Type*}
    (hX : 0 < X) (hA : 0 ≤ A) (I : ℕ → Finset ι) (v : ℕ → ι → ℕ → ℕ)
    (c : ℕ → ι → ℂ) (hcount : ∀ n, (I n).card ≤ n.divisors.card^d)
    (hc : ∀ n, ∀ j ∈ I n, ‖c n j‖ ≤ A) (hv : ∀ n, ∀ j ∈ I n, ∀ i < b, v n j i ∣ n) :
    (∫ α : Torus, ‖∑ n ∈ Finset.Ioc 0 X,
      (∑ j ∈ I n, c n j * ((∏ i ∈ Finset.range b, (truncatedSieve z K (v n j i) : ℂ)) -
        ∏ i ∈ Finset.range b, (roughIndicator z (v n j i) : ℂ))) * phase (n : ℤ) α‖^2 ∂haar) ≤
      (A * ((2:ℝ)^b-1))^2 *
        Real.sqrt ((X : ℝ) * (1 + Real.log X)^(2^(4*d)-1)) *
        Real.sqrt (∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z K n : ℝ)^(4*b)) := by
  refine sieve_fourier_L2_error_of_bound X b d (truncatedSieve z K) (sieveErrorMajorant z K)
    hX hA I v c hcount hc fun n hn j hj i hi ↦ ?_
  have hvi : v n j i ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hv n j hj i hi))
  exact (truncated_sieve_error hvi z K).trans
    (by exact_mod_cast sieveErrorMajorant_mono hn (hv n j hj i hi) (z := z) (K := K))

#print axioms integral_sq_finite_fourier
#print axioms sieve_product_error
#print axioms sieve_fourier_L2_error_of_bound
#print axioms sieve_fourier_L2_error

end
end GoldbachT12.L16
