import GoldbachT12.L16.Stopping
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Positivity

/-! Exact and truncated inclusion–exclusion over the small prime factors. -/

open scoped BigOperators ArithmeticFunction.Moebius

namespace GoldbachT12
namespace L16

noncomputable section

def smallPrimeFactors (z : ℝ) (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < z)

/-- The sum defining `U_{z,K}` in the divisor formulation. -/
def truncatedSieve (z : ℝ) (K n : ℕ) : ℤ :=
  ∑ q ∈ n.divisors.filter (fun q ↦ (∀ p : ℕ, p ∈ q.primeFactors → (p : ℝ) < z) ∧
    q.primeFactors.card ≤ K), μ q

def binomialTruncation (m K : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (K+1), (-1)^j * (m.choose j : ℤ)

private theorem squarefree_small_product {z : ℝ} {n : ℕ} {P : Finset ℕ}
    (hP : P ⊆ smallPrimeFactors z n) : Squarefree (∏ p ∈ P, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP hp)).1
    have pq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP hq)).1
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes pp pq).mpr hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP hp)).1).squarefree

private theorem primeFactors_small_product {z : ℝ} {n : ℕ} {P : Finset ℕ}
    (hP : P ⊆ smallPrimeFactors z n) : (∏ p ∈ P, p).primeFactors = P :=
  Nat.primeFactors_prod (fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hP hp)).1)

theorem truncatedSieve_eq_binomial {n : ℕ} (hn : n ≠ 0) (z : ℝ) (K : ℕ) :
    truncatedSieve z K n = binomialTruncation (smallPrimeFactors z n).card K := by
  classical
  let P := smallPrimeFactors z n
  let Q := n.divisors.filter (fun q ↦ (∀ p : ℕ, p ∈ q.primeFactors → (p : ℝ) < z) ∧
    q.primeFactors.card ≤ K)
  have hQ : (∑ q ∈ Q, μ q) = ∑ q ∈ Q.filter Squarefree, μ q := by
    exact (Finset.sum_filter_of_ne (fun q _ hq ↦ ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hq)).symm
  have hs : (∑ q ∈ Q.filter Squarefree, μ q) =
      ∑ s ∈ P.powerset.filter (fun s ↦ s.card ≤ K), (-1 : ℤ)^s.card := by
    refine Finset.sum_bij' (fun q _ ↦ q.primeFactors) (fun s _ ↦ ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hQq, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd, hprim, hc⟩ := Finset.mem_filter.mp hQq
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun p hp ↦ ?_), hc⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn hp, hprim p hp⟩
    · intro s hs
      obtain ⟨hsub, hc⟩ := Finset.mem_filter.mp hs
      have hsub' := Finset.mem_powerset.mp hsub
      have hf := primeFactors_small_product hsub'
      have hd : (∏ p ∈ s, p) ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _
        (fun p hp ↦ (Finset.mem_filter.mp (hsub' hp)).1)).trans (Nat.prod_primeFactors_dvd n)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩, ?_⟩,
        squarefree_small_product hsub'⟩
      rw [hf]
      exact ⟨fun p hp ↦ (Finset.mem_filter.mp (hsub' hp)).2, hc⟩
    · intro q hq
      exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq).2
    · intro s hs
      exact primeFactors_small_product (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
    · intro q hq
      have hsq := (Finset.mem_filter.mp hq).2
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.cardFactors_apply,
        ← Nat.toFinset_factors]
      rw [List.toFinset_card_of_nodup hsq.nodup_primeFactorsList]
  change (∑ q ∈ Q, μ q) = _
  rw [hQ, hs, Finset.sum_filter, Finset.sum_powerset]
  have hgroup (j : ℕ) :
      (∑ s ∈ P.powersetCard j, if s.card ≤ K then (-1 : ℤ)^s.card else 0) =
        if j ≤ K then (-1 : ℤ)^j * (P.card.choose j : ℤ) else 0 := by
    calc
      _ = ∑ s ∈ P.powersetCard j, if j ≤ K then (-1 : ℤ)^j else 0 :=
        Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        split <;> simp [mul_comm]
  simp only [hgroup]
  unfold binomialTruncation
  rw [← Finset.sum_filter]
  by_cases hK : K ≤ P.card
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.right, fun hj ↦ ⟨hj.trans hK, hj⟩⟩
  · have hsub : Finset.range (P.card+1) ⊆ Finset.range (K+1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
      have hj' : P.card < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
      simp [Nat.choose_eq_zero_of_lt (show (smallPrimeFactors z n).card < j from hj')])]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    exact Finset.filter_eq_self.mpr (fun j hj ↦ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (by omega))

private theorem binomial_truncation_error (m K : ℕ) :
    |binomialTruncation m K - (if m = 0 then 1 else 0)| ≤ (m.choose (K+1) : ℤ) := by
  cases m with
  | zero =>
    unfold binomialTruncation
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ m =>
    simp only [binomialTruncation, Int.alternating_sum_range_choose_eq_choose, Nat.succ_ne_zero,
      if_false, sub_zero, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast]
    rw [Nat.choose_succ_succ]
    exact_mod_cast Nat.le_add_right (m.choose K) (m.choose (K+1))

theorem truncated_sieve_error {n : ℕ} (hn : n ≠ 0) (z : ℝ) (K : ℕ) :
    |truncatedSieve z K n - roughIndicator z n| ≤ ((smallPrimeFactors z n).card.choose (K+1) : ℤ) := by
  classical
  have hR : Rough z n ↔ (smallPrimeFactors z n).card = 0 := by
    simp [Rough, hn, smallPrimeFactors, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]
  rw [truncatedSieve_eq_binomial hn, roughIndicator, if_congr hR rfl rfl]
  exact binomial_truncation_error _ _

theorem truncated_prefix_length {q K : ℕ} {z : ℝ} (hz : 1 ≤ z) (hμ : μ q ≠ 0)
    (hprim : ∀ p ∈ q.primeFactors, (p : ℝ) < z) (hK : q.primeFactors.card ≤ K) : (q : ℝ) ≤ z^K := by
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  calc
    (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _p ∈ q.primeFactors, z := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun p hp ↦ (hprim p hp).le)
    _ = z^q.primeFactors.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hz hK

#print axioms truncatedSieve_eq_binomial
#print axioms truncated_sieve_error
#print axioms truncated_prefix_length

end
end L16
end GoldbachT12
