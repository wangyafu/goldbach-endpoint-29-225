import GoldbachT12.L16.TruncatedSieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Counting multiples gives the exponential moment for the number of small prime factors. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

def primesBelow (z : ℝ) : Finset ℕ := (Finset.range ⌈z⌉₊).filter Nat.Prime

theorem mem_primesBelow {z : ℝ} {p : ℕ} : p ∈ primesBelow z ↔ Nat.Prime p ∧ (p : ℝ) < z := by
  simp [primesBelow, Nat.lt_ceil, and_comm]

theorem primeProduct_dvd_iff {P : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ P, Nat.Prime p) : (∏ p ∈ P, p) ∣ n ↔ P ⊆ n.primeFactors := by
  constructor
  · intro h p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp, (Finset.dvd_prod_of_mem _ hp).trans h, hn⟩
  · intro h
    exact (Finset.prod_dvd_prod_of_subset P n.primeFactors id h).trans (Nat.prod_primeFactors_dvd n)

theorem primeProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < ∏ p ∈ P, p :=
  Finset.prod_pos (fun p hp ↦ (hP p hp).pos)

theorem smallPrimeFactors_eq_filter {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    smallPrimeFactors z n = (primesBelow z).filter (· ∣ n) := by
  ext p
  simp only [smallPrimeFactors, Finset.mem_filter, Nat.mem_primeFactors, mem_primesBelow]
  tauto

theorem harmonic_eq_sum_Ioc (N : ℕ) :
    (∑ p ∈ Finset.Ioc 0 N, (p : ℝ)⁻¹) = (harmonic N : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  refine Finset.sum_bij' (fun p _ ↦ p - 1) (fun p _ ↦ p + 1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := Finset.mem_Ioc.mp hp
    exact Finset.mem_range.mpr (by omega)
  · intro p hp
    have := Finset.mem_range.mp hp
    exact Finset.mem_Ioc.mpr (by omega)
  · intro p hp
    have := (Finset.mem_Ioc.mp hp).1
    omega
  · intro p _
    omega
  · intro p hp
    have := (Finset.mem_Ioc.mp hp).1
    rw [show p - 1 + 1 = p by omega]

private theorem primesBelow_reciprocal_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ primesBelow z, (p : ℝ)⁻¹ ≤ 1 + Real.log z := by
  have hz' : 1 ≤ z := by linarith
  have hs : primesBelow z ⊆ Finset.Ioc 0 ⌊z⌋₊ := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := mem_primesBelow.mp hp
    exact Finset.mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor hlt.le⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦ by positivity)).trans ?_
  rw [harmonic_eq_sum_Ioc]
  exact harmonic_floor_le_one_add_log z hz'

theorem smallPrime_productMoment (X : ℕ) (z : ℝ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ primesBelow z, 0 ≤ f p) :
    ∑ n ∈ Finset.Ioc 0 X, ∏ p ∈ smallPrimeFactors z n, (1 + f p) ≤
      (X : ℝ) * ∏ p ∈ primesBelow z, (1 + f p / p) := by
  classical
  let Q := primesBelow z
  let prodN (s : Finset ℕ) := ∏ p ∈ s, p
  have hsum (n : ℕ) (hn : n ≠ 0) : (∏ p ∈ smallPrimeFactors z n, (1 + f p)) =
      ∑ s ∈ Q.powerset, if prodN s ∣ n then (∏ p ∈ s, f p) else 0 := by
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext s
    rw [Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset, smallPrimeFactors_eq_filter hn]
    by_cases hs : s ⊆ Q
    · rw [primeProduct_dvd_iff hn (fun p hp ↦ (mem_primesBelow.mp (hs hp)).1)]
      simp only [hs, true_and]
      exact ⟨fun h p hp ↦ Nat.mem_primeFactors.mpr
        ⟨(mem_primesBelow.mp (hs hp)).1, (Finset.mem_filter.mp (h hp)).2, hn⟩,
        fun h p hp ↦ Finset.mem_filter.mpr ⟨hs hp, (Nat.mem_primeFactors.mp (h hp)).2.1⟩⟩
    · exact iff_of_false (fun h ↦ hs (h.trans (Finset.filter_subset _ _))) (fun h ↦ hs h.1)
  calc
    _ = ∑ n ∈ Finset.Ioc 0 X, ∑ s ∈ Q.powerset, if prodN s ∣ n then (∏ p ∈ s, f p) else 0 :=
      Finset.sum_congr rfl fun n hn ↦ hsum n (Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1)
    _ = ∑ s ∈ Q.powerset, ((X / prodN s : ℕ) : ℝ) * ∏ p ∈ s, f p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ s ∈ Q.powerset, (X : ℝ) * ∏ p ∈ s, (f p / p) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsub := Finset.mem_powerset.mp hs
      have hprod := primeProduct_pos (fun p hp ↦ (mem_primesBelow.mp (hsub hp)).1)
      have hprod' : (0 : ℝ) < prodN s := by exact_mod_cast hprod
      have hd : ((X / prodN s : ℕ) : ℝ) ≤ (X : ℝ) / (prodN s : ℝ) :=
        (le_div_iff₀ hprod').mpr (by exact_mod_cast Nat.div_mul_le_self X (prodN s))
      calc
        _ ≤ (X : ℝ) / (prodN s : ℝ) * ∏ p ∈ s, f p :=
          mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun p hp ↦ hf p (hsub hp))
        _ = _ := by rw [Finset.prod_div_distrib, ← Nat.cast_prod]; simp only [prodN]; ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]

theorem smallPrime_exponentialMoment (X : ℕ) (z : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ n ∈ Finset.Ioc 0 X, (1 + c)^(smallPrimeFactors z n).card ≤
      (X : ℝ) * ∏ p ∈ primesBelow z, (1 + c / p) := by
  simpa only [Finset.prod_const] using smallPrime_productMoment X z (fun _ ↦ c) (fun _ _ ↦ hc)

theorem smallPrime_exponentialMoment_le {X : ℕ} {z c : ℝ} (hz : 2 ≤ z) (hc : 0 ≤ c) :
    ∑ n ∈ Finset.Ioc 0 X, (1+c)^(smallPrimeFactors z n).card ≤
      (X : ℝ) * Real.exp (c * (1 + Real.log z)) := by
  refine (smallPrime_exponentialMoment X z hc).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg X))
  refine (Real.prod_one_add_le_exp_sum _ (fun p ↦ div_nonneg hc (Nat.cast_nonneg p))).trans
    (Real.exp_le_exp.mpr ?_)
  simpa only [div_eq_mul_inv, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (primesBelow_reciprocal_le hz) hc

#print axioms primeProduct_dvd_iff
#print axioms smallPrime_productMoment
#print axioms smallPrime_exponentialMoment
#print axioms smallPrime_exponentialMoment_le

end
end GoldbachT12.L16
