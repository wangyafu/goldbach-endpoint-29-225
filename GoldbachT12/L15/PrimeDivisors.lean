import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds for the distinct prime divisors and all divisors of a nonzero difference. -/

open scoped BigOperators

namespace GoldbachT12
namespace L15

theorem prime_divisor_count {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ n) : (s.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have hsub : s ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, hn⟩
  have hprod : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ s.card ≤ n := calc
    _ = ∏ _p ∈ s, 2 := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun p hp ↦ (hs p hp).1.two_le)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod
  have hreal : (2 : ℝ) ^ s.card ≤ (n : ℝ) := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal

/-- The divisor function admits a uniform subpower bound. -/
theorem divisor_count_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K * (n : ℝ)^ε := by
  let r : ℝ := (2 : ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let A : ℝ := max 1 (r - 1)⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hAr : 1 ≤ A * (r - 1) := calc
    _ = (r - 1)⁻¹ * (r - 1) := (inv_mul_cancel₀ (sub_pos.mpr hr).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hr.le)
  have hnsmall (k : ℕ) : (k : ℝ) + 1 ≤ A * r ^ k := calc
    _ ≤ A * (1 + (k : ℝ) * (r - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hAr (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (by linarith) k) hA0
  have hnlarge (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, add_comm] using
      one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 2 by norm_num) k
  refine ⟨A ^ B, pow_pos (zero_lt_one.trans_le hA) _, ?_⟩
  intro n hn
  let P := n.primeFactors
  let a (p : ℕ) : ℝ := if p < B then A else 1
  have hprodA : (∏ p ∈ P, a p) ≤ A ^ B := by
    have hsub : P.filter (· < B) ⊆ Finset.range B := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hc : (P.filter (· < B)).card ≤ B := by simpa using Finset.card_le_card hsub
    dsimp only [a]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ hA hc
  have hprodN : (∏ p ∈ P, ((p : ℝ)^ε) ^ n.factorization p) = (n : ℝ)^ε := by
    have heq (p : ℕ) : ((p : ℝ)^ε) ^ n.factorization p = ((p ^ n.factorization p : ℕ) : ℝ)^ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) _), mul_comm ε,
        Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) _), ← Nat.cast_pow]
    simp_rw [heq]
    calc
      _ = (∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℝ)) ^ ε :=
        Real.finsetProd_rpow P (fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ))
          (fun p _ ↦ Nat.cast_nonneg _) ε
      _ = _ := by
        have hN : ∏ p ∈ P, p ^ n.factorization p = n := (Nat.prod_primeFactors_pow_factorization hn).symm
        rw [← Nat.cast_prod, hN]
  have hfactor (p : ℕ) (hp : p ∈ P) :
      (n.factorization p : ℝ) + 1 ≤ a p * ((p : ℝ)^ε) ^ n.factorization p := by
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpε : r ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) htwo hε.le
    by_cases hpB : p < B
    · dsimp only [a]
      rw [if_pos hpB]
      exact (hnsmall _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hpε _) hA0)
    · have hBP : (B : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt hpB
      have hb : (2 : ℝ) ^ (1 / ε) ≤ (B : ℝ) := Nat.le_ceil _
      have hl := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (hb.trans hBP) hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hε.ne', Real.rpow_one] at hl
      dsimp only [a]
      rw [if_neg hpB, one_mul]
      exact (hnlarge _).trans (pow_le_pow_left₀ (by norm_num) hl _)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ P, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]; push_cast; rfl
    _ ≤ ∏ p ∈ P, a p * ((p : ℝ)^ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ ↦ by positivity) hfactor
    _ = (∏ p ∈ P, a p) * (n : ℝ)^ε := by rw [Finset.prod_mul_distrib, hprodN]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprodA (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms prime_divisor_count
#print axioms divisor_count_subpower

end L15
end GoldbachT12
