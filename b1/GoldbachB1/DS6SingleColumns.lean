import GoldbachB1.DS6SingleWindows
import Goldbach.DoubleSieve6PiecesWeights

/-! Exact affine L16 decomposition of the constant and Type I DS6 columns. -/

open Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def singleColumnBranch (g : Grid) (D : Table) (X k : ℕ) (I : ℝ × ℝ)
    (hits : Finset (Finset (Fin (k + 1)) × ℝ)) : RoughPrimeBranch (k + 1) 1 :=
  singlePrimeBranch (singleSliceWindows g k I ∪ productComparisonWindows (singleRatioWalls g k) hits)
    ((Real.log (x X) / D.scale * (D.coeff (singleRatioKey g k hits) : ℝ) : ℝ) : ℂ)

theorem singleColumnBranch_scale_le (g : Grid) (D : Table) (hD : D.Valid) {X : ℕ} (hX : 1 ≤ X)
    (k : ℕ) (I : ℝ × ℝ) (hits : Finset (Finset (Fin (k + 1)) × ℝ)) :
    ‖(singleColumnBranch g D X k I hits).scale‖ ≤ coefficientBudget D * logScale X := by
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hlog : 0 ≤ Real.log (x X) := Real.log_nonneg hx
  have hdiv : |Real.log (x X) / (D.scale : ℝ)| ≤ logScale X := by
    rw [abs_div, abs_of_nonneg hlog, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (div_le_self hlog (Nat.one_le_cast.mpr hD)).trans ?_
    unfold x logScale
    have h := Real.log_le_log (zero_lt_one.trans_le hx) (show (X : ℝ) ≤ 2 * X by linarith)
    linarith only [h]
  simp only [singleColumnBranch, singlePrimeBranch, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hdiv (coeff_abs_le D _) (abs_nonneg _) ((abs_nonneg _).trans hdiv)).trans_eq (mul_comm _ _)

private theorem singleRatioCoeff_eq (g : Grid) (hg : 0 < g.denominator) (D : Table)
    {k n d : ℕ} (hn : 1 < n) (hd : d ∣ n) (hk : d.primeFactorsList.length = k)
    (I : ℝ × ℝ) (hIl : 0 < I.1) (hIr : 0 < I.2) :
    (if ∀ f ∈ singleSliceWindows g k I, f.Holds n (singlePrimeLabels k n d) then
        (D.coeff (singleRatioKey g k (belowProductWalls (singleRatioWalls g k) n (singlePrimeLabels k n d))) : ℝ)
      else 0) = if outputTest I n then singleColumn g D n d else 0 := by
  simp only [singleSliceWindows_holds g hg I hIl hIr hn hd hk, singleRatioKey_eq g hg hn hd hk]
  have hd₀ := Nat.pos_of_dvd_of_pos hd (zero_lt_one.trans hn)
  by_cases hOut : outputTest I n
  · by_cases h0 : k = 0
    · have hnil : d.primeFactorsList = [] := List.length_eq_zero_iff.mp (hk.trans h0)
      have hd₁ : d = 1 := ((Nat.primeFactorsList_eq_nil d).mp hnil).resolve_left hd₀.ne'
      simp [hOut, h0, hd₁, singleColumn]
    · have hd₁ : 1 < d := by
        by_contra! h
        have he : d = 1 := by omega
        exact h0 (by simpa [he, Nat.primeFactorsList_one] using hk.symm)
      by_cases hproper : d < n <;> by_cases hgate : below g g.typeILimit n d <;>
        simp [hOut, h0, hd₁, hd₁.ne', hproper, hgate, singleColumn, typeIMark]
  · simp [hOut]

private theorem undeletedSingle_eq_sum (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    (undeletedSingle g D t I X n : ℂ) = ∑ d ∈ n.divisors,
      ((Real.log (x X) / D.scale : ℝ) : ℂ) *
        ((if outputTest (I X) n then singleColumn g D n d else 0 : ℝ) : ℂ) *
        ((srPhi (sr2Z (Y X) t) d : ℂ) * (srPhi (sr2Z (Y X) t) (n / d) : ℂ)) := by
  unfold undeletedSingle
  by_cases hout : outputTest (I X) n
  · simp only [hout, if_true, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  · simp [hout]

/-- These finitely many one-cofactor branches recover the exact squarefree
single-column weight at every point of the DS6 transform. -/
theorem squarefreeSingleColumns_as_roughBranches (g : Grid) (hg : 0 < g.denominator) (D : Table)
    {t : ℝ} (ht : 1 / 8 < t) (I : ℕ → ℝ × ℝ) {X : ℕ} (hX : 3 ≤ X)
    (hIl : 0 < (I X).1) (hIr : 0 < (I X).2) {n : ℕ} (hnY : n ≤ Y X) :
    (∑ k ∈ range 8, ∑ hits ∈ (singleRatioWalls g k).powerset,
        (singleColumnBranch g D X k (I X) hits).originalWeight (sr2Z (Y X) t) n) =
      if Squarefree n then (undeletedSingle g D t I X n : ℂ) else 0 := by
  let Z := sr2Z (Y X) t
  by_cases hsf : Squarefree n
  · rw [if_pos hsf, undeletedSingle_eq_sum]
    have hn₀ : 0 < n := Nat.pos_of_ne_zero hsf.ne_zero
    by_cases hn : 1 < n
    · simp only [singleColumnBranch, sum_singlePrimeBranch_originalWeight hn hsf]
      rw [sum_comm]
      refine sum_congr rfl fun d hd ↦ ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd₀ := Nat.pos_of_dvd_of_pos hdn hn₀
      by_cases hrough : srPhi Z d = 1
      · let k := d.primeFactorsList.length
        have hk : k ∈ range 8 := mem_range.mpr (Nat.lt_succ_of_le
          (DS5Pieces.rough_length_le_seven hX hd₀ ((Nat.le_of_dvd hn₀ hdn).trans hnY) ht hrough))
        rw [sum_eq_single_of_mem k hk]
        · let v := singlePrimeLabels k n d
          have hKey := singleRatioCoeff_eq g hg D (k := k) hn hdn rfl (I X) hIl hIr
          have hmul (P : Prop) [Decidable P] (a b : ℂ) :
              (if P then a * b else 0) = (if P then a else 0) * b := by split <;> simp_all
          have hscale (P : Prop) [Decidable P] (a b : ℝ) :
              (if P then ((a * b : ℝ) : ℂ) else 0) = (a : ℂ) * ((if P then b else 0 : ℝ) : ℂ) := by
            split <;> simp_all
          simp only [show d.primeFactorsList.length = k from rfl, true_and, hmul, hscale, hKey]
        · intro j _ hne
          have hlen : d.primeFactorsList.length ≠ j := Ne.symm hne
          simp [hlen]
      · have hz : srPhi Z d = 0 := by
          unfold srPhi at hrough ⊢
          split_ifs at hrough ⊢ <;> simp_all
        simp [Z, hz]
    · have he : n = 1 := by omega
      subst n
      simp only [outputTest, Nat.cast_one, lt_irrefl, false_and, if_false, Complex.ofReal_zero,
        mul_zero, zero_mul, sum_const_zero]
      refine sum_eq_zero fun k _ ↦ sum_eq_zero fun hits _ ↦ ?_
      rw [singleColumnBranch, singlePrimeBranch_originalWeight (by decide : 0 < 1) hsf]
      refine sum_eq_zero fun d _ ↦ if_neg fun h ↦ ?_
      have hw : outputLogWindow (k + 1) 1 true true ∈
          singleSliceWindows g k (I X) ∪ productComparisonWindows (singleRatioWalls g k) hits := by
        unfold singleSliceWindows
        exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
      have hp := h.2 _ hw
      simpa [outputLogWindow_holds (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 1)] using hp
  · simp [RoughPrimeBranch.originalWeight, hsf]

#print axioms squarefreeSingleColumns_as_roughBranches

end

end GoldbachT12.B1
