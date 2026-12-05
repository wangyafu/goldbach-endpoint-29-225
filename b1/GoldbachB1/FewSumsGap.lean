import GoldbachT12.Endpoint.Targets

/-! Quantitative smallness of the physical comparison on few-representation sums. -/

open Finset

namespace GoldbachT12.B1

open Endpoint

def sumQuarterAnchor (X : ℕ) (j : Fin 4) : ℕ := X + j.val * X / 4

/-- Each local quarter lies in the closed version of the upstream target
interval at its own scale. The closed lower endpoint includes the dyadic edge. -/
theorem sumQuarter_closed_anchor {X n : ℕ} {b : ℝ} {j : Fin 4}
    (hX : 32 ≤ X) (hn : (n : ℤ) ∈ sumQuarter X b j) :
    let Y := sumQuarterAnchor X j
    X ≤ Y ∧ Y ≤ 2 * X ∧ Y ≤ n ∧ n ≤ Y + Y / 4 := by
  obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hn
  have hj : j.val * X / 4 ≤ X := Nat.div_le_of_le_mul (Nat.mul_le_mul_right X j.isLt.le)
  let Y := sumQuarterAnchor X j
  have hY : (Y : ℤ) = (X : ℤ) + ((j.val : ℤ) * (X : ℤ)) / 4 := by
    simp only [Y, sumQuarterAnchor, Int.natCast_add, Int.natCast_ediv, Int.natCast_mul,
      Int.cast_ofNat_Int]
  have hX' : (32 : ℤ) ≤ X := by exact_mod_cast hX
  have hbounds : (Y : ℤ) ≤ n ∧ (n : ℤ) ≤ Y + (Y : ℤ) / 4 := by
    rw [hY]
    fin_cases j <;> norm_num at hlo hhi ⊢ <;> omega
  refine ⟨Nat.le_add_right .., by simpa [sumQuarterAnchor, two_mul] using Nat.add_le_add_left hj X,
    Int.ofNat_le.mp hbounds.1, ?_⟩
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_add, Int.natCast_ediv, Int.cast_ofNat_Int] using hbounds.2

/-- The signed physical comparison can charge only genuine prime pairs. A
uniform logarithmic weight bound turns the number of such pairs into a linear
error on the few-representation set. -/
theorem fewSums_physical_le {X n : ℕ} (hX : 2 ≤ X) {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hn : (n : ℤ) ∈ fewSums X b) (K : ℕ → ℕ → ℝ)
    (hoff : ∀ p ∈ Icc 1 n, ¬ (p.Prime ∧ (n - p).Prime) → K p (n - p) ≤ 0)
    (hprime : ∀ p ∈ Icc 1 n, p.Prime → (n - p).Prime → K p (n - p) ≤ M * Real.log n ^ 2) :
    (∑ p ∈ Icc 1 n, K p (n - p)) ≤ 2 * M * b * X := by
  classical
  obtain ⟨m, hm, he⟩ := mem_map.mp hn
  have hmn : m = n := natEmbedding.injective he
  subst m
  obtain ⟨hinterval, _, hcount⟩ := mem_filter.mp hm
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hinterval
  have hn₂ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn₂
  have hfilter : (Icc 1 n).filter (fun p ↦ p.Prime ∧ (n - p).Prime) =
      (Icc 2 n).filter (fun p ↦ p.Prime ∧ (n - p).Prime) := by
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp, hnp⟩
      exact ⟨⟨hp.two_le, hpn⟩, hp, hnp⟩
    · rintro ⟨⟨hp₂, hpn⟩, hp, hnp⟩
      exact ⟨⟨by omega, hpn⟩, hp, hnp⟩
  calc
    _ ≤ ∑ p ∈ Icc 1 n, if p.Prime ∧ (n - p).Prime then M * Real.log n ^ 2 else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      split_ifs with h
      · exact hprime p hp h.1 h.2
      · exact hoff p hp h
    _ = (goldbachRepresentations n : ℝ) * (M * Real.log n ^ 2) := by
      rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, goldbachRepresentations]
    _ ≤ (b * n / Real.log n ^ 2) * (M * Real.log n ^ 2) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hM (sq_nonneg _))
    _ = M * b * n := by field_simp
    _ ≤ 2 * M * b * X := by
      have hhi' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hhi
      calc
        _ ≤ M * b * (2 * X) := mul_le_mul_of_nonneg_left hhi' (mul_nonneg hM hb)
        _ = _ := by ring

theorem exists_fewSums_centered_gap {M margin : ℝ} (hM : 0 ≤ M) (hm : 0 < margin) :
    ∃ b : ℝ, 0 < b ∧ ∀ {X n : ℕ}, 2 ≤ X → (n : ℤ) ∈ fewSums X b →
      ∀ (K : ℕ → ℕ → ℝ) (model : ℝ),
        (∀ p ∈ Icc 1 n, ¬ (p.Prime ∧ (n - p).Prime) → K p (n - p) ≤ 0) →
        (∀ p ∈ Icc 1 n, p.Prime → (n - p).Prime → K p (n - p) ≤ M * Real.log n ^ 2) →
        margin * X ≤ model → (∑ p ∈ Icc 1 n, K p (n - p)) - model ≤ -(margin / 2) * X := by
  let b := margin / (4 * (M + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, ?_⟩
  intro X n hX hn K model hoff hp hmX
  have hcharge := fewSums_physical_le hX hb.le hM hn K hoff hp
  have hcoef : 2 * M * b ≤ margin / 2 := by
    change 2 * M * (margin / (4 * (M + 1))) ≤ margin / 2
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 4 * (M + 1) by positivity)]
    nlinarith only [hm]
  have hscaled := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  linarith only [hcharge, hmX, hscaled]

#print axioms sumQuarter_closed_anchor
#print axioms fewSums_physical_le
#print axioms exists_fewSums_centered_gap

end GoldbachT12.B1
