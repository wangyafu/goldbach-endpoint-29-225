import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact stopping at the least prime factor, including products of rough slots. -/

open scoped BigOperators

namespace GoldbachT12
namespace L16

noncomputable section

def Rough (z : ℝ) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, z ≤ (p : ℝ)

/-- The indicator `Φ_z` with `Φ_z(1) = 1` and `Φ_z(0) = 0`. -/
def roughIndicator (z : ℝ) (n : ℕ) : ℤ := by
  classical
  exact if Rough z n then 1 else 0

theorem rough_iff_minFac {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    Rough z n ↔ n = 1 ∨ z ≤ (n.minFac : ℝ) := by
  constructor
  · intro hr
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr (hr.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd n, hn⟩))
  · rintro (rfl | h)
    · simp [Rough]
    · refine ⟨hn, fun p hp ↦ h.trans ?_⟩
      have ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact_mod_cast Nat.minFac_le_of_dvd hp'.two_le hd

theorem rough_div_prime_iff_minFac {n p : ℕ} (hp : p ∈ n.primeFactors) :
    Rough (p : ℝ) (n/p) ↔ p = n.minFac := by
  obtain ⟨hpp, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hn1 : n ≠ 1 := by intro h; exact hpp.not_dvd_one (h ▸ hdvd)
  have hfac : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have hquot : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hpp.pos).ne'
  constructor
  · intro hr
    have hmin := Nat.minFac_prime hn1
    have hdiv : n.minFac ∣ p * (n / p) := by rw [hfac]; exact Nat.minFac_dvd n
    obtain ha | hb := hmin.dvd_mul.mp hdiv
    · exact (hpp.dvd_iff_eq hmin.ne_one).mp ha
    · have hh := hr.2 _ (Nat.mem_primeFactors.mpr ⟨hmin, hb, hquot⟩)
      have hi : p ≤ n.minFac := by exact_mod_cast hh
      exact le_antisymm hi (Nat.minFac_le_of_dvd hpp.two_le hdvd)
  · intro heq
    refine ⟨hquot, fun q hq ↦ ?_⟩
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    have hqdn : q ∣ n := hfac ▸ hqd.trans (dvd_mul_left (n/p) p)
    rw [heq]
    exact_mod_cast Nat.minFac_le_of_dvd hqp.two_le hqdn

def stoppingSum (z Z : ℝ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ z ≤ (p : ℝ) ∧ (p : ℝ) < Z),
    roughIndicator p (n/p)

theorem stoppingSum_eq_indicator {n : ℕ} (hn : n ≠ 0) (hn1 : n ≠ 1) (z Z : ℝ) :
    stoppingSum z Z n = if z ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) < Z then 1 else 0 := by
  classical
  let P := n.primeFactors.filter (fun p : ℕ ↦ z ≤ (p : ℝ) ∧ (p : ℝ) < Z)
  have hm : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn⟩
  have hoff (p : ℕ) (hp : p ∈ P) (hne : p ≠ n.minFac) : roughIndicator p (n/p) = 0 := by
    simp [roughIndicator, rough_div_prime_iff_minFac (Finset.mem_filter.mp hp).1, hne]
  change (∑ p ∈ P, roughIndicator p (n/p)) = _
  by_cases h : z ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) < Z
  · have hx : n.minFac ∈ P := Finset.mem_filter.mpr ⟨hm, h⟩
    rw [Finset.sum_eq_single_of_mem n.minFac hx hoff, if_pos h]
    simp [roughIndicator, rough_div_prime_iff_minFac hm]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp ↦ hoff p hp fun heq ↦ h ?_
    have hmem : n.minFac ∈ P := heq ▸ hp
    exact (Finset.mem_filter.mp hmem).2

theorem rough_stopping_identity {z Z : ℝ} (hzZ : z ≤ Z) (n : ℕ) :
    roughIndicator Z n = roughIndicator z n - stoppingSum z Z n := by
  classical
  by_cases h0 : n = 0
  · subst n; simp [roughIndicator, Rough, stoppingSum]
  by_cases h1 : n = 1
  · subst n; simp [roughIndicator, Rough, stoppingSum]
  rw [stoppingSum_eq_indicator h0 h1]
  simp only [roughIndicator, rough_iff_minFac h0, h1, false_or]
  by_cases hz : z ≤ (n.minFac : ℝ)
  · by_cases hZ : Z ≤ (n.minFac : ℝ)
    · simp [hz, hZ, not_lt_of_ge hZ]
    · simp [hz, hZ, lt_of_not_ge hZ]
  · have hZ : ¬ Z ≤ (n.minFac : ℝ) := fun hZ ↦ hz (hzZ.trans hZ)
    simp [hz, hZ]

private theorem product_hybrid (a b : ℕ → ℤ) (k : ℕ) :
    (∏ i ∈ Finset.range k, b i) = (∏ i ∈ Finset.range k, a i) -
      ∑ i ∈ Finset.range k, (a i - b i) * (∏ j ∈ Finset.range i, a j) * (∏ j ∈ Finset.Ico (i + 1) k, b j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hs : (∑ i ∈ Finset.range k,
        (a i - b i) * (∏ j ∈ Finset.range i, a j) * (∏ j ∈ Finset.Ico (i + 1) (k + 1), b j)) =
      (∑ i ∈ Finset.range k,
        (a i - b i) * (∏ j ∈ Finset.range i, a j) * (∏ j ∈ Finset.Ico (i + 1) k, b j)) * b k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
      ring
    rw [hs, Finset.Ico_self, Finset.prod_empty, ih]
    ring

/-- Exact product stopping, with every neighboring roughness factor left exact. -/
theorem rough_product_stopping {z Z : ℝ} (hzZ : z ≤ Z) (v : ℕ → ℕ) (b : ℕ) :
    (∏ i ∈ Finset.range b, roughIndicator Z (v i)) = (∏ i ∈ Finset.range b, roughIndicator z (v i)) -
      ∑ i ∈ Finset.range b, stoppingSum z Z (v i) * (∏ j ∈ Finset.range i, roughIndicator z (v j)) *
        (∏ j ∈ Finset.Ico (i + 1) b, roughIndicator Z (v j)) := by
  rw [product_hybrid (fun i ↦ roughIndicator z (v i)) (fun i ↦ roughIndicator Z (v i)) b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rough_stopping_identity hzZ (v i)]
  congr 2
  ring

#print axioms rough_stopping_identity
#print axioms rough_product_stopping

end
end L16
end GoldbachT12
