import GoldbachB1.SinglePrimeBranch
import GoldbachT12.L22_ProductTruncation

/-! Regroup the exact L22 product sieve by marked divisor times frozen prefix. -/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace GoldbachT12.B1

open L16 L22

noncomputable section

private theorem sum_divisor_prefixes {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (F : ℕ → ℕ → R) :
    (∑ d ∈ n.divisors, ∑ q ∈ (n / d).divisors, F d q) =
      ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, F d (m / d) := by
  rw [sum_sigma' n.divisors, sum_sigma' n.divisors]
  refine sum_bij' (fun v _ ↦ ⟨v.1 * v.2, v.1⟩) (fun v _ ↦ ⟨v.2, v.1 / v.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, q⟩ hv
    obtain ⟨hd, hq⟩ := mem_sigma.mp hv
    have hdn := Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hq)
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.pos_of_dvd_of_pos hdn hn).ne'⟩⟩
  · rintro ⟨m, d⟩ hv
    obtain ⟨hm, hd⟩ := mem_sigma.mp hv
    have hdm := Nat.dvd_of_mem_divisors hd
    have hmn := Nat.dvd_of_mem_divisors hm
    have hdn := hdm.trans hmn
    have hd₀ := Nat.pos_of_dvd_of_pos hdn hn
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
    · exact (Nat.dvd_div_iff_mul_dvd hdn).mpr (by rwa [Nat.mul_div_cancel' hdm])
    · exact (Nat.div_pos (Nat.le_of_dvd hn hdn) hd₀).ne'
  · rintro ⟨d, q⟩ hv
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).1) hn)]
  · rintro ⟨m, d⟩ hv
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2)]
  · rintro ⟨d, q⟩ hv
    change F d q = F d ((d * q) / d)
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).1) hn)]

def singlePrefixFactor (z H : ℝ) (q : ℕ) : ℂ :=
  if (∀ p ∈ q.primeFactors, (p : ℝ) < z) ∧ (q : ℝ) ≤ H then (μ q : ℂ) else 0

def singleFreeWeight {k : ℕ} (z H : ℝ) (Z : ℕ) (scale : ℂ) (m d : ℕ) : ℂ :=
  if d.primeFactorsList.length = k then
    scale * ((Goldbach.srPhi Z d : ℂ) * singlePrefixFactor z H (m / d))
  else 0

theorem singlePrimeBranch_productFreePart {k n Z : ℕ} (hn : 0 < n)
    (W : Finset (BranchLogForm (k + 1))) (scale : ℂ) (z H : ℝ) :
    productFreePart (singlePrimeBranch W scale) z H Z n =
      ∑ m ∈ n.divisors, ∑ d ∈ m.divisors,
        if ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d) then singleFreeWeight (k := k) z H Z scale m d else 0 := by
  unfold productFreePart
  simp only [prod_range_one, singlePrimeBranch]
  change (∑ v ∈ factorLabels (k + 1) n, (singlePrimeBranch W scale).coefficient Z n v *
    (productSieve z H (v 0) : ℂ)) = _
  rw [singlePrimeBranch_cofactor_sum (Z := Z) hn W scale
    (fun q ↦ (productSieve z H q : ℂ))]
  let F (d q : ℕ) := if ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d) then
    if d.primeFactorsList.length = k then
      scale * ((Goldbach.srPhi Z d : ℂ) * singlePrefixFactor z H q) else 0
    else (0 : ℂ)
  calc
    _ = ∑ d ∈ n.divisors, ∑ q ∈ (n / d).divisors, F d q := by
      refine sum_congr rfl fun d _ ↦ ?_
      have h : (productSieve z H (n / d) : ℂ) = ∑ q ∈ (n / d).divisors, singlePrefixFactor z H q := by
        rw [productSieve, Int.cast_sum, smoothDivisors, filter_filter, sum_filter] <;> rfl
      by_cases hk : d.primeFactorsList.length = k <;>
        by_cases hwin : ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d) <;>
        simp [hk, hwin, F, h, mul_sum]
    _ = _ := sum_divisor_prefixes hn F

#print axioms singlePrimeBranch_productFreePart

end

end GoldbachT12.B1
