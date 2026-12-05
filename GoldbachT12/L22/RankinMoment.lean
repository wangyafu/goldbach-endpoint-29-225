import GoldbachT12.L16.PrimeMoments
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Rankin's tilt for the distinct small primes of each output and its finite Euler moment. -/

open scoped BigOperators

namespace GoldbachT12.L22

open L16

noncomputable section

def longDivisors (z H : ℝ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun q : ℕ ↦ H < (q:ℝ) ∧ Squarefree q ∧ ∀ p : ℕ, p ∈ q.primeFactors → (p:ℝ) < z)

def longDivisorCount (z H : ℝ) (n : ℕ) : ℕ := (longDivisors z H n).card

private theorem longDivisors_subset_factors {z H : ℝ} {n q : ℕ} (hq : q ∈ longDivisors z H n) :
    q.primeFactors ⊆ smallPrimeFactors z n := by
  obtain ⟨hn,_,_,hz⟩ := Finset.mem_filter.mp hq
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hn
  exact fun p hp ↦ Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd hne hp,hz p hp⟩

theorem longDivisorCount_le (z H : ℝ) (n : ℕ) : longDivisorCount z H n ≤ 2^(smallPrimeFactors z n).card := by
  rw [longDivisorCount, ← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn Nat.primeFactors (fun q hq ↦ Finset.mem_powerset.mpr
    (longDivisors_subset_factors hq)) ?_
  intro a ha b hb h
  rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.1,
    ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2.2.1, h]

private theorem primorial_ge_long {z H : ℝ} {n q : ℕ} (hq : q ∈ longDivisors z H n) :
    H < ((∏ p ∈ smallPrimeFactors z n, p : ℕ) : ℝ) := by
  have hs := (Finset.mem_filter.mp hq).2.2.1
  have hprod : q ≤ ∏ p ∈ smallPrimeFactors z n, p := by
    calc
      _ = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (longDivisors_subset_factors hq)
        (fun _ hp _ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)
  exact (Finset.mem_filter.mp hq).2.1.trans_le (by exact_mod_cast hprod)

private theorem rankin_pointwise (m n : ℕ) {z H δ : ℝ} (hH : 0 < H) (hm : 0 < m) (hδ : 0 ≤ δ) :
    (longDivisorCount z H n : ℝ)^m ≤ H^(-δ) * (∏ p ∈ smallPrimeFactors z n, (2:ℝ)^m * (p:ℝ)^δ) := by
  by_cases h : (longDivisors z H n).Nonempty
  · obtain ⟨q,hq⟩ := h
    have hcount : (longDivisorCount z H n : ℝ) ≤ (2:ℝ)^(smallPrimeFactors z n).card := by
      exact_mod_cast longDivisorCount_le z H n
    have hprod : H^δ ≤ ∏ p ∈ smallPrimeFactors z n, (p:ℝ)^δ := by
      have hp := Real.rpow_le_rpow hH.le (primorial_ge_long hq).le hδ
      rwa [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ ↦ Nat.cast_nonneg p)] at hp
    have hinv : H^(-δ) * (H^δ) = 1 := by rw [← Real.rpow_add hH, neg_add_cancel, Real.rpow_zero]
    have hunit : 1 ≤ H^(-δ) * ∏ p ∈ smallPrimeFactors z n, (p:ℝ)^δ :=
      hinv ▸ mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hH.le _)
    calc
      _ ≤ ((2:ℝ)^(smallPrimeFactors z n).card)^m := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
      _ = ∏ _p ∈ smallPrimeFactors z n, (2:ℝ)^m := by
        rw [Finset.prod_const, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib]
        have hu := mul_le_mul_of_nonneg_left hunit (show 0 ≤ ∏ _p ∈ smallPrimeFactors z n, (2:ℝ)^m by positivity)
        simpa only [mul_one, mul_left_comm] using hu
  · rw [longDivisorCount, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_pow hm.ne']
    positivity

theorem rankin_longDivisorMoment (X m : ℕ) {z H δ : ℝ} (hH : 0 < H) (hm : 0 < m) (hδ : 0 ≤ δ) :
    ∑ n ∈ Finset.Ioc 0 X, (longDivisorCount z H n : ℝ)^m ≤
      (X:ℝ)*H^(-δ) * ∏ p ∈ primesBelow z, (1+(2:ℝ)^m * (p:ℝ)^(δ-1)) := by
  let f (p : ℕ) : ℝ := (2:ℝ)^m * (p:ℝ)^δ - 1
  have hf (p : ℕ) (hp : p ∈ primesBelow z) : 0 ≤ f p := by
    apply sub_nonneg.mpr
    have h := (mem_primesBelow.mp hp).1.one_le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow (by exact_mod_cast h) hδ)
  calc
    _ ≤ H^(-δ) * ∑ n ∈ Finset.Ioc 0 X, ∏ p ∈ smallPrimeFactors z n, (1+f p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ by simpa only [f, add_sub_cancel] using rankin_pointwise m n hH hm hδ
    _ ≤ H^(-δ) * ((X:ℝ) * ∏ p ∈ primesBelow z, (1+f p/p)) :=
      mul_le_mul_of_nonneg_left (smallPrime_productMoment X z f hf) (Real.rpow_nonneg hH.le _)
    _ ≤ _ := by
      rw [mul_left_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.prod_le_prod (fun p hp ↦ add_nonneg zero_le_one (div_nonneg (hf p hp) (Nat.cast_nonneg p))) ?_
      intro p hp
      have hp' : (0:ℝ) < p := by exact_mod_cast (mem_primesBelow.mp hp).1.pos
      rw [Real.rpow_sub hp', Real.rpow_one, ← mul_div_assoc]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hp'.le) 1

#print axioms longDivisorCount_le
#print axioms rankin_longDivisorMoment

end
end GoldbachT12.L22
