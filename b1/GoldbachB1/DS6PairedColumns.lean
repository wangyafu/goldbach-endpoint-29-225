import GoldbachB1.PairedColumnExpansion
import Goldbach.DoubleSieve6PiecesWeights

/-! The paired columns of the actual clipped DS6 tables are finite L16 branch sums. -/

open Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

private def tagKnots (g : Grid) (i : Fin 3) (knots : List ℕ) : Finset (Fin 3 × ℝ) :=
  knots.toFinset.image fun b ↦ (i, knotExponent g b)

def pairedRatioWalls (g : Grid) : Finset (Fin 3 × ℝ) :=
  (tagKnots g 0 g.primeKnots ∪ tagKnots g 1 g.sideKnots) ∪ tagKnots g 2 g.sideKnots

private def decodeRatioBin (g : Grid) (i : Fin 3) (knots : List ℕ) (hits : Finset (Fin 3 × ℝ)) : ℕ :=
  (knots.filter fun b ↦ decide ((i, knotExponent g b) ∉ hits)).length

private theorem decodeRatioBin_eq (g : Grid) (hg : 0 < g.denominator) (i : Fin 3) (n : ℕ)
    (v : Fin 3 → ℕ) (knots : List ℕ) (walls : Finset (Fin 3 × ℝ)) (hw : tagKnots g i knots ⊆ walls) :
    decodeRatioBin g i knots (belowRatioWalls walls n v) = g.bin knots (relative n (v i)) := by
  have hden : (0 : ℝ) < g.denominator := Nat.cast_pos.mpr hg
  rw [decodeRatioBin, bin_eq_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  have hmem := hw (mem_image_of_mem (fun e ↦ (i, knotExponent g e)) (List.mem_toFinset.mpr hb))
  have hpred : (i, knotExponent g b) ∉ belowRatioWalls walls n v ↔
      (b : ℝ) ≤ g.denominator * relative n (v i) := by
    simp only [belowRatioWalls, mem_filter, hmem, true_and, not_lt]
    unfold knotExponent relative
    rw [div_le_iff₀ hden, mul_comm (Real.log (v i) / Real.log n)]
  exact decide_eq_decide.mpr hpred

def pairedRatioCoefficient (g : Grid) (D : Table) (hits : Finset (Fin 3 × ℝ)) : ℝ :=
  rectangleCoeff D (decodeRatioBin g 0 g.primeKnots hits - 1,
    decodeRatioBin g 1 g.sideKnots hits, decodeRatioBin g 2 g.sideKnots hits)

theorem pairedRatioCoefficient_abs_le (g : Grid) (D : Table) (hits : Finset (Fin 3 × ℝ)) :
    |pairedRatioCoefficient g D hits| ≤ 2 * coefficientBudget D := by
  let a := decodeRatioBin g 0 g.primeKnots hits - 1
  let b := decodeRatioBin g 1 g.sideKnots hits
  let c := decodeRatioBin g 2 g.sideKnots hits
  let P := D.coeff (.full a)
  let Q := D.coeff (.split a (min b c) none)
  let R := D.coeff (.split a (min b c) (some (max b c)))
  change |(P : ℝ) + ((Q + R : ℤ) : ℝ) / 2| ≤ _
  rw [Int.cast_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [coeff_abs_le D (.full a), coeff_abs_le D (.split a (min b c) none),
    coeff_abs_le D (.split a (min b c) (some (max b c))), abs_add_le (Q : ℝ) (R : ℝ)]

theorem pairedRatioBranch_scale_le (g : Grid) (D : Table) (hD : D.Valid) {X : ℕ} (hX : 1 ≤ X)
    (hits : Finset (Fin 3 × ℝ)) (windows : Finset (BranchLogForm 3)) :
    ‖(pairedPrimeBranch windows ((Real.log (x X) / D.scale * pairedRatioCoefficient g D hits : ℝ) : ℂ)).scale‖ ≤
      (2 * coefficientBudget D) * logScale X := by
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hlog : 0 ≤ Real.log (x X) := Real.log_nonneg hx
  have hdiv : |Real.log (x X) / (D.scale : ℝ)| ≤ logScale X := by
    rw [abs_div, abs_of_nonneg hlog, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (div_le_self hlog (Nat.one_le_cast.mpr hD)).trans ?_
    unfold x logScale
    have h := Real.log_le_log (zero_lt_one.trans_le hx) (show (X : ℝ) ≤ 2 * X by linarith)
    linarith only [h]
  simp only [pairedPrimeBranch, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hdiv (pairedRatioCoefficient_abs_le g D hits) (abs_nonneg _) ((abs_nonneg _).trans hdiv)).trans_eq
    (mul_comm _ _)

private theorem pairedRatioCoefficient_eq (g : Grid) (hg : 0 < g.denominator) (D : Table)
    (n p u : ℕ) :
    pairedRatioCoefficient g D (belowRatioWalls (pairedRatioWalls g) n (pairedPrimeLabels n p u)) =
      rectangleCoeff D (g.primeCell (relative n p), g.bin g.sideKnots (relative n u),
        g.bin g.sideKnots (relative n ((n / p) / u))) := by
  have h₀ : tagKnots g 0 g.primeKnots ⊆ pairedRatioWalls g := by
    intro w hw
    exact mem_union_left _ (mem_union_left _ hw)
  have h₁ : tagKnots g 1 g.sideKnots ⊆ pairedRatioWalls g := by
    intro w hw
    exact mem_union_left _ (mem_union_right _ hw)
  have h₂ : tagKnots g 2 g.sideKnots ⊆ pairedRatioWalls g := subset_union_right
  unfold pairedRatioCoefficient
  rw [decodeRatioBin_eq g hg 0 n _ _ _ h₀, decodeRatioBin_eq g hg 1 n _ _ _ h₁,
    decodeRatioBin_eq g hg 2 n _ _ _ h₂]
  rfl

def pairedOutputWindows (g : Grid) (I : ℝ × ℝ) : Finset (BranchLogForm 3) :=
  {outputLogWindow 3 I.1 true true, outputLogWindow 3 I.2 false false,
    outputLogWindow 3 1 true true, ratioLogWindow 0 (knotExponent g g.shortLimit) false true,
    ratioLogWindow 1 0 true true, ratioLogWindow 2 0 true true}

private theorem pairedOutputWindows_holds (g : Grid) (hg : 0 < g.denominator) (I : ℝ × ℝ)
    (hIl : 0 < I.1) (hIr : 0 < I.2) {n p u : ℕ} (hn : 1 < n) :
    (∀ f ∈ pairedOutputWindows g I, f.Holds n (pairedPrimeLabels n p u)) ↔
      outputTest I n ∧ below g g.shortLimit n p ∧ 1 < u ∧ 1 < (n / p) / u := by
  have hx := zero_lt_one.trans hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hden : (0 : ℝ) < g.denominator := Nat.cast_pos.mpr hg
  have h₀ : Real.log (p : ℝ) / Real.log (n : ℝ) < knotExponent g g.shortLimit ↔ below g g.shortLimit n p := by
    unfold below knotExponent
    change _ / _ < _ / _ ↔ (g.denominator : ℝ) * (Real.log (p : ℝ) / Real.log (n : ℝ)) < _
    rw [lt_div_iff₀ hden, mul_comm]
  have hside (q : ℕ) : 0 < Real.log (q : ℝ) / Real.log n ↔ 1 < q := by
    rw [lt_div_iff₀ hlog, zero_mul, Real.log_pos_iff (Nat.cast_nonneg _), Nat.one_lt_cast]
  have hp : pairedPrimeLabels n p u 0 = p := rfl
  have hu : pairedPrimeLabels n p u 1 = u := rfl
  have hv : pairedPrimeLabels n p u 2 = (n / p) / u := rfl
  simp only [pairedOutputWindows, forall_mem_insert, mem_singleton, forall_eq,
    outputLogWindow_holds hx hIl, outputLogWindow_holds hx hIr, outputLogWindow_holds hx zero_lt_one,
    ratioLogWindow_holds hn, Bool.true_eq, if_true, Bool.false_eq_true, if_false, hp, hu, hv,
    hside, h₀, outputTest]
  tauto

private theorem srPhi_prime (Z p : ℕ) (hp : p.Prime) :
    srPhi Z p = if Z ≤ p then 1 else 0 := by
  simp [srPhi, hp.pos, hp.primeFactors]

/-- This equality uses the actual squarefree two-cofactor part of `sharpWeight`.
Each summand has one marked prime and two L16 rough slots. -/
theorem pairedColumns_as_roughBranches (g : Grid) (hg : 0 < g.denominator) (D : Table)
    (t : ℝ) (I : ℕ → ℝ × ℝ) (X : ℕ) (hIl : 0 < (I X).1) (hIr : 0 < (I X).2) {n : ℕ}
    (hn : 1 < n) (hsf : Squarefree n) :
    (∑ hits ∈ (pairedRatioWalls g).powerset,
        (pairedPrimeBranch (pairedOutputWindows g (I X) ∪ comparisonRatioWindows (pairedRatioWalls g) hits)
          ((Real.log (x X) / D.scale * pairedRatioCoefficient g D hits : ℝ) : ℂ)).originalWeight
            (sr2Z (Y X) t) n) = (undeletedPair g D t I X n : ℂ) := by
  let Z := sr2Z (Y X) t
  rw [sum_pairedPrimeBranch_originalWeights hn hsf]
  simp_rw [pairedOutputWindows_holds g hg (I X) hIl hIr hn, pairedRatioCoefficient_eq g hg D]
  unfold undeletedPair
  by_cases hOut : outputTest (I X) n
  · rw [if_pos hOut]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    have hprime := (Nat.mem_primeFactors.mp hp).1
    rw [srPhi_prime Z p hprime]
    by_cases hZ : Z ≤ p <;>
      by_cases htest : below g g.shortLimit n p ∧ 1 < u ∧ 1 < (n / p) / u <;>
      simp [hOut, Z, hZ, htest, pairedColumn, rectangleCoeff, splitMark, mul_assoc]
  · rw [if_neg hOut, Complex.ofReal_zero]
    simp [hOut]

theorem squarefreePairedColumns_as_roughBranches (g : Grid) (hg : 0 < g.denominator) (D : Table)
    (t : ℝ) (I : ℕ → ℝ × ℝ) (X : ℕ) (hIl : 0 < (I X).1) (hIr : 0 < (I X).2) (n : ℕ) :
    (∑ hits ∈ (pairedRatioWalls g).powerset,
        (pairedPrimeBranch (pairedOutputWindows g (I X) ∪ comparisonRatioWindows (pairedRatioWalls g) hits)
          ((Real.log (x X) / D.scale * pairedRatioCoefficient g D hits : ℝ) : ℂ)).originalWeight
            (sr2Z (Y X) t) n) = if Squarefree n then (undeletedPair g D t I X n : ℂ) else 0 := by
  by_cases hsf : Squarefree n
  · rw [if_pos hsf]
    by_cases hn : 1 < n
    · exact pairedColumns_as_roughBranches g hg D t I X hIl hIr hn hsf
    · have hn₀ : n ≠ 0 := hsf.ne_zero
      have he : n = 1 := by omega
      subst n
      simp [pairedPrimeBranch_originalWeight (by decide : 0 < 1) hsf, undeletedPair, outputTest]
  · simp [RoughPrimeBranch.originalWeight, hsf]

#print axioms pairedColumns_as_roughBranches
#print axioms squarefreePairedColumns_as_roughBranches

end

end GoldbachT12.B1
