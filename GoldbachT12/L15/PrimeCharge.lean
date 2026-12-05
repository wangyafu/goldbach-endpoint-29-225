import GoldbachT12.L15.PrimeRows
import GoldbachT12.L15.PrimeDivisors

/-! Charging each nonzero difference to the primes that divide it. -/

open scoped BigOperators

namespace GoldbachT12
namespace L15

noncomputable section

theorem support_difference_bound (p : ProbabilityWeight) {P : ℝ} (hp : p.HasSpanAtMost P)
    {x y : ℤ} (hx : x ∈ p.coeff.support) (hy : y ∈ p.coeff.support) : ((x - y).natAbs : ℝ) ≤ P := by
  obtain ⟨m, hm⟩ := hp
  have hx₁ : (m : ℝ) ≤ x := by exact_mod_cast (hm x hx).1
  have hy₁ : (m : ℝ) ≤ y := by exact_mod_cast (hm y hy).1
  have hx₂ : (x : ℝ) - m ≤ P := by simpa only [Int.cast_sub] using (hm x hx).2
  have hy₂ : (y : ℝ) - m ≤ P := by simpa only [Int.cast_sub] using (hm y hy).2
  have ha : ((x - y).natAbs : ℝ) = |((x - y : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ha, Int.cast_sub, abs_le]
  constructor <;> linarith

theorem prime_divisors_of_difference {x y : ℤ} (hxy : x ≠ y) {A : Finset ℕ}
    (hA : ∀ n ∈ A, Nat.Prime n) :
    ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) * Real.log 2 ≤ Real.log (x - y).natAbs := by
  refine prime_divisor_count (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy)) _ fun n hn ↦ ?_
  obtain ⟨hnA, hnD⟩ := Finset.mem_filter.mp hn
  exact ⟨hA n hnA, Int.natCast_dvd.mp hnD⟩

/-- A fixed nonzero difference determines at most one quotient for each short prime. -/
theorem correlation_prime_charge (p : ProbabilityWeight) (A : Finset ℕ) (J : Finset ℤ)
    (hA : ∀ n ∈ A, Nat.Prime n) (hJ : (0 : ℤ) ∉ J) (cost : ℕ → ℤ → ℝ)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hcard : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) ≤ D)
    (hcost : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, ∀ n ∈ A, ∀ j ∈ J,
      x - y = j * n → cost n j ≤ B) :
    ∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * cost n j ≤ D * B := by
  classical
  let S₀ := p.coeff.support
  let w : ℤ → ℝ := p.coeff
  let charge (x y : ℤ) (n : ℕ) (j : ℤ) := if x - y = j * n then cost n j else 0
  have hsum (x y : ℤ) (hx : x ∈ S₀) (hy : y ∈ S₀) : ∑ n ∈ A, ∑ j ∈ J, charge x y n j ≤ D * B := by
    by_cases hxy : x = y
    · have hz (n : ℕ) (hn : n ∈ A) (j : ℤ) (hj : j ∈ J) : charge x y n j = 0 := by
        have hj0 : j ≠ 0 := fun h ↦ hJ (h ▸ hj)
        have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (hA n hn).ne_zero
        exact if_neg (by rw [hxy, sub_self]; exact (mul_ne_zero hj0 hn0).symm)
      rw [show (∑ n ∈ A, ∑ j ∈ J, charge x y n j) = 0 from
        Finset.sum_eq_zero (fun n hn ↦ Finset.sum_eq_zero (fun j hj ↦ hz n hn j hj))]
      exact mul_nonneg hD hB
    · calc
        _ ≤ ∑ n ∈ A, if (n : ℤ) ∣ x - y then B else 0 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (hA n hn).ne_zero
          by_cases hex : ∃ j ∈ J, x - y = j * n
          · obtain ⟨j, hj, hd⟩ := hex
            rw [Finset.sum_eq_single j]
            · have hdiv : (n : ℤ) ∣ x - y := ⟨j, hd.trans (mul_comm _ _)⟩
              simpa [charge, hd, hdiv] using hcost x hx y hy n hn j hj hd
            · intro k hk hkj
              exact if_neg fun h ↦ hkj (mul_right_cancel₀ hn0 (h.symm.trans hd))
            · exact fun h ↦ (h hj).elim
          · rw [Finset.sum_eq_zero (fun j hj ↦ if_neg (fun h ↦ hex ⟨j, hj, h⟩))]
            split <;> simp [hB]
        _ = ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) * B := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard x hx y hy hxy) hB
  have hswap : (∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * cost n j) =
      ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * (∑ n ∈ A, ∑ j ∈ J, charge x y n j) := calc
    _ = ∑ n ∈ A, ∑ j ∈ J, ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * charge x y n j := by
      simp only [correlation, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, charge, w, S₀]
    _ = ∑ x ∈ S₀, ∑ y ∈ S₀, ∑ n ∈ A, ∑ j ∈ J, (w x * w y) * charge x y n j := by
      simp only [Finset.sum_comm (s := J) (t := S₀), Finset.sum_comm (s := A) (t := S₀)]
    _ = _ := by simp only [Finset.mul_sum]
  rw [hswap]
  calc
    _ ≤ ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * (D * B) := by
      refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_left (hsum x y hx hy) (mul_nonneg (p.nonneg x) (p.nonneg y))
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, S₀, w, p.mass_one, one_mul]

#print axioms support_difference_bound
#print axioms prime_divisors_of_difference
#print axioms correlation_prime_charge

end
end L15
end GoldbachT12
