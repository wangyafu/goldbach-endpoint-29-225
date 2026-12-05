import GoldbachT12.L22.RankinMoment

/-! Möbius inversion with a product cutoff, and its pointwise long-divisor error. -/

open scoped BigOperators ArithmeticFunction.Moebius

namespace GoldbachT12.L22

open L16

noncomputable section

def smoothDivisors (z : ℝ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun q ↦ ∀ p : ℕ, p ∈ q.primeFactors → (p:ℝ) < z)

def productSieve (z H : ℝ) (n : ℕ) : ℤ := ∑ q ∈ (smoothDivisors z n).filter (fun q : ℕ ↦ (q:ℝ) ≤ H), μ q

theorem productSieve_prefix {z H : ℝ} {n q : ℕ}
    (hq : q ∈ (smoothDivisors z n).filter (fun q : ℕ ↦ (q:ℝ) ≤ H)) :
    (q:ℝ) ≤ H ∧ |μ q| ≤ 1 := ⟨(Finset.mem_filter.mp hq).2, ArithmeticFunction.abs_moebius_le_one⟩

theorem smoothDivisors_sum {n : ℕ} (hn : n ≠ 0) (z : ℝ) :
    ∑ q ∈ smoothDivisors z n, μ q = roughIndicator z n := by
  let K := (smallPrimeFactors z n).card
  have h : |truncatedSieve z K n - roughIndicator z n| ≤ 0 := by
    have h0 : (smallPrimeFactors z n).card.choose (K+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    simpa only [h0, Nat.cast_zero] using truncated_sieve_error hn z K
  have ht : truncatedSieve z K n = roughIndicator z n := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [← ht, truncatedSieve]
  congr 1
  ext q
  simp only [smoothDivisors, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1,h.2,?_⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp h.1).1 hn hp,h.2 p hp⟩

theorem longDivisorCount_mono {n v : ℕ} {z H : ℝ} (hn : n ≠ 0) (hv : v ∣ n) :
    longDivisorCount z H v ≤ longDivisorCount z H n := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hvq, hs⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hvq).1.trans hv,hn⟩,hs⟩

theorem productSieve_error {n : ℕ} (hn : n ≠ 0) (z H : ℝ) :
    |productSieve z H n - roughIndicator z n| ≤ (longDivisorCount z H n : ℤ) := by
  classical
  let T := (smoothDivisors z n).filter (fun q : ℕ ↦ ¬ (q:ℝ) ≤ H)
  have h := Finset.sum_filter_add_sum_filter_not (smoothDivisors z n) (fun q : ℕ ↦ (q:ℝ) ≤ H) (fun q ↦ μ q)
  change productSieve z H n + (∑ q ∈ T, μ q) = ∑ q ∈ smoothDivisors z n, μ q at h
  rw [smoothDivisors_sum hn z] at h
  rw [← h, sub_add_cancel_left, abs_neg]
  have hs : T.filter Squarefree = longDivisors z H n := by
    ext q
    simp only [T, smoothDivisors, longDivisors, Finset.mem_filter, not_le]
    tauto
  calc
    _ ≤ ∑ q ∈ T, |μ q| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ T.filter Squarefree, (1:ℤ) := by
      simp only [ArithmeticFunction.abs_moebius, Finset.sum_filter]
    _ = _ := by rw [hs, longDivisorCount]; simp

theorem productSieve_error_of_dvd {n v : ℕ} (hn : n ≠ 0) (hv : v ∣ n) (z H : ℝ) :
    |productSieve z H v - roughIndicator z v| ≤ (longDivisorCount z H n : ℤ) := by
  have hvi : v ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hv))
  exact (productSieve_error hvi _ _).trans (by exact_mod_cast longDivisorCount_mono hn hv (z := z) (H := H))

#print axioms productSieve_prefix
#print axioms smoothDivisors_sum
#print axioms productSieve_error_of_dvd

end
end GoldbachT12.L22
