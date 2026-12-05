import GoldbachB1.PairedPrimeBranch
import GoldbachB1.SingleFreePrefix

/-! Expand both small-prime prefixes of the L22 free part of a paired column. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16 L22
open scoped ArithmeticFunction.Moebius

noncomputable section

theorem productSieve_eq_sum_prefixFactors (z H : ℝ) (n : ℕ) :
    (productSieve z H n : ℂ) = ∑ q ∈ n.divisors, singlePrefixFactor z H q := by
  rw [productSieve, Int.cast_sum, smoothDivisors, filter_filter, sum_filter]
  rfl

theorem singlePrefixFactor_norm_le_one (z H : ℝ) (q : ℕ) : ‖singlePrefixFactor z H q‖ ≤ 1 := by
  unfold singlePrefixFactor
  split_ifs
  · rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  · simp

theorem pairedPrimeBranch_productFreePart_coeff {n Z : ℕ} (hn : 0 < n)
    (W : Finset (BranchLogForm 3)) (scale : ℂ) (z H : ℝ) :
    productFreePart (pairedPrimeBranch W scale) z H Z n =
      ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
        (if Z ≤ p ∧ ∀ g ∈ W, g.Holds n (pairedPrimeLabels n p u) then scale else 0) *
          ((productSieve z H u : ℂ) * (productSieve z H ((n / p) / u) : ℂ)) := by
  have hP : n.divisors.filter Nat.Prime = n.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, and_comm]
  rw [productFreePart, sum_factorLabels_three hn, ← hP, sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hprime : p.Prime
  · rw [if_pos hprime]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [pairedPrimeBranch, RoughPrimeBranch.coefficient, RoughPrimeBranch.markedCondition,
      mem_singleton, forall_eq, Fin.cons_zero, hprime, true_and, Nat.cast_le,
      prod_range_succ, prod_range_zero, if_true, if_false, Nat.one_ne_zero, one_mul]
    rfl
  · rw [if_neg hprime]
    exact sum_eq_zero fun u _ ↦ by
      simp [pairedPrimeBranch, RoughPrimeBranch.coefficient, RoughPrimeBranch.markedCondition, hprime]

theorem pairedPrimeBranch_productFreePart {n Z : ℕ} (hn : 0 < n)
    (W : Finset (BranchLogForm 3)) (scale : ℂ) (z H : ℝ) :
    productFreePart (pairedPrimeBranch W scale) z H Z n =
      ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
        if Z ≤ p ∧ ∀ g ∈ W, g.Holds n (pairedPrimeLabels n p u) then
          ∑ e₁ ∈ u.divisors, ∑ e₂ ∈ ((n / p) / u).divisors,
            scale * (singlePrefixFactor z H e₁ * singlePrefixFactor z H e₂)
        else 0 := by
  rw [pairedPrimeBranch_productFreePart_coeff hn]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · simp only [productSieve_eq_sum_prefixFactors, sum_mul, mul_sum]
    rw [sum_comm]
  · simp

theorem singlePrefixFactor_support {z H : ℝ} {q : ℕ} (h : singlePrefixFactor z H q ≠ 0) :
    (∀ p ∈ q.primeFactors, (p : ℝ) < z) ∧ (q : ℝ) ≤ H := by
  by_contra hn
  exact h (if_neg hn)

theorem pairedPrefix_product_le {X e₁ e₂ : ℕ} {z r : ℝ} (hX : 0 < X)
    (h₁ : singlePrefixFactor z ((X : ℝ) ^ r) e₁ ≠ 0)
    (h₂ : singlePrefixFactor z ((X : ℝ) ^ r) e₂ ≠ 0) :
    ((e₁ * e₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 * r) := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  rw [Nat.cast_mul, two_mul, Real.rpow_add hx]
  exact mul_le_mul (singlePrefixFactor_support h₁).2 (singlePrefixFactor_support h₂).2 (by positivity) (by positivity)

def prefixIndices (z H : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun a ↦ singlePrefixFactor z H a ≠ 0

theorem prefixIndices_card (z H : ℝ) (X : ℕ) (hH : 0 ≤ H) :
    (prefixIndices z H X).card ≤ H := by
  have hs : prefixIndices z H X ⊆ Icc 1 ⌊H⌋₊ := by
    intro a ha
    obtain ⟨ha, hf⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, Nat.le_floor (singlePrefixFactor_support hf).2⟩
  have hc : (prefixIndices z H X).card ≤ ⌊H⌋₊ := (card_le_card hs).trans (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hH)

#print axioms productSieve_eq_sum_prefixFactors
#print axioms singlePrefixFactor_norm_le_one
#print axioms pairedPrimeBranch_productFreePart_coeff
#print axioms pairedPrimeBranch_productFreePart
#print axioms pairedPrefix_product_le
#print axioms prefixIndices_card

end

end GoldbachT12.B1
