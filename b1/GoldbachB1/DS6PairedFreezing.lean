import GoldbachB1.DS6PairedColumns
import GoldbachB1.FreeSpectrumSupport
import GoldbachB1.PairedFreePrefix
import Goldbach.DoubleSieve6PiecesFreezing
import Batteries.Tactic.OpenPrivate

/-! Freeze only the moving gates of the actual two-prefix L22 polynomial. -/

open Filter Finset Goldbach Goldbach.DS5Pieces Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L22
open scoped ArithmeticFunction.Moebius
open private pairedOutputWindows_holds pairedRatioCoefficient_eq from GoldbachB1.DS6PairedColumns

noncomputable section

def pairedFreeWeightAt (g : Grid) (D : Table) (I : ℝ × ℝ) (X Z : ℕ) (z H base : ℝ) (n : ℕ) : ℂ :=
  if outputTest I n then
    ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
      if Z ≤ p then
        ((Real.log (x X) / D.scale * pairedColumn g D base p u (n / p / u) : ℝ) : ℂ) *
          ((productSieve z H u : ℂ) * (productSieve z H (n / p / u) : ℂ))
      else 0
  else 0

theorem ds6Paired_productFreePart_eq (g : Grid) (hg : 0 < g.denominator) (D : Table)
    (I : ℝ × ℝ) (hIl : 0 < I.1) (hIr : 0 < I.2) {n : ℕ} (hn : 0 < n) (X Z : ℕ) (z H : ℝ) :
    (∑ hits ∈ (pairedRatioWalls g).powerset,
      productFreePart (pairedPrimeBranch (pairedOutputWindows g I ∪ comparisonRatioWindows (pairedRatioWalls g) hits)
        ((Real.log (x X) / D.scale * pairedRatioCoefficient g D hits : ℝ) : ℂ)) z H Z n) =
      pairedFreeWeightAt g D I X Z z H n n := by
  simp_rw [pairedPrimeBranch_productFreePart_coeff hn]
  by_cases hn₁ : 1 < n
  · rw [sum_comm]
    unfold pairedFreeWeightAt
    by_cases hOut : outputTest I n
    · rw [if_pos hOut]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases hp : Z ≤ p
      · simp only [hp, if_true, true_and, ← sum_mul]
        rw [sum_comparisonRatioWindows hn₁]
        simp only [pairedOutputWindows_holds g hg I hIl hIr hn₁, pairedRatioCoefficient_eq g hg D]
        by_cases htest : below g g.shortLimit n p ∧ 1 < u ∧ 1 < (n / p) / u <;>
          simp [hOut, htest, Goldbach.DS6.Pieces.pairedColumn, rectangleCoeff, splitMark]
      · simp [hp]
    · rw [if_neg hOut]
      refine sum_eq_zero fun p _ ↦ ?_
      rw [sum_comm]
      refine sum_eq_zero fun u _ ↦ ?_
      by_cases hp : Z ≤ p
      · simp only [hp, true_and, ← sum_mul]
        rw [sum_comparisonRatioWindows hn₁]
        simp [pairedOutputWindows_holds g hg I hIl hIr hn₁, hOut]
      · simp [hp]
  · have he : n = 1 := by omega
    subst n
    simp [pairedFreeWeightAt, outputTest]

theorem pairedFreeWeightAt_frozen {g : Grid} (hg : 0 < g.denominator) (D : Table) (I : ℝ × ℝ)
    {X n Z : ℕ} (hX : 3 ≤ X) (hn : n ∈ Icc 1 (Y X)) {z H lo hi ξ : ℝ}
    (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X) (hnI : (n : ℝ) ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ x X ^ (1 - ξ)) (hlo1 : 1 < lo) (hnlo : (n : ℝ) < 2 * lo)
    (hoff : ∀ γ ∈ movingWalls g, n ∉ wall X γ ξ 1) :
    pairedFreeWeightAt g D I X Z z H n n = pairedFreeWeightAt g D I X Z z H lo n := by
  unfold pairedFreeWeightAt
  by_cases h : outputTest I n
  · simp only [if_pos h]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun u hu ↦ ?_
    have hprod : p * u * (n / p / u) = n := by
      rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
        Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    rw [pairedColumn_frozen hg D hX hn (Nat.prime_of_mem_primeFactors hp) hprod
      hlo hhi hnI hwidth hlo1 hnlo hoff]
  · simp only [if_neg h]

theorem pairedFreeWeightAt_error_support {g : Grid} (hg : 0 < g.denominator) (D : Table) (I : ℝ × ℝ)
    {X n Z : ℕ} (hX : 3 ≤ X) (hn : n ∈ Icc 1 (Y X)) {z H lo hi ξ : ℝ}
    (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X) (hnI : (n : ℝ) ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ x X ^ (1 - ξ)) (hlo1 : 1 < lo) (hnlo : (n : ℝ) < 2 * lo)
    (hne : pairedFreeWeightAt g D I X Z z H n n ≠ pairedFreeWeightAt g D I X Z z H lo n) :
    n ∈ (movingWalls g).biUnion (fun γ ↦ wall X γ ξ 1) := by
  by_contra hout
  apply hne
  exact pairedFreeWeightAt_frozen hg D I hX hn hlo hhi hnI hwidth hlo1 hnlo
    (fun γ hγ hWall ↦ hout (mem_biUnion.mpr ⟨γ, hγ, hWall⟩))

theorem ds6_freezing_wall_union_card (g : Grid) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((movingWalls g).biUnion (fun γ ↦ wall X γ ξ 1)).card : ℝ) ≤ C * x X ^ (1 - δ) := by
  obtain ⟨β, hβ, hb⟩ := movingWalls_lt_one g
  let δ := min ξ (1 - β)
  have hδ : 0 < δ := lt_min hξ (sub_pos.mpr hβ)
  have hδξ : δ ≤ ξ := min_le_left _ _
  have hδβ : β ≤ 1 - δ := by have h := min_le_right ξ (1 - β); change δ ≤ _ at h; linarith
  let C : ℝ := 132 * (movingWalls g).card + 1
  refine ⟨δ, C, hδ, by dsimp only [C]; positivity, fun X hX ↦ ?_⟩
  have hx := (SieveRangePieces.one_lt_x hX).le
  have hcard (γ : ℝ) (hγ : γ ∈ movingWalls g) :
      ((wall X γ ξ 1).card : ℝ) ≤ 132 * x X ^ (1 - δ) := by
    obtain ⟨hγ₀, hγβ⟩ := hb γ hγ
    have h4 : (4 : ℝ) ^ γ ≤ 4 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (hγβ.trans hβ.le)
    have h16 : (16 : ℝ) ^ γ ≤ 16 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (hγβ.trans hβ.le)
    have hp := Real.rpow_le_rpow_of_exponent_le hx (hγβ.trans hδβ)
    have hw := Real.rpow_le_rpow_of_exponent_le hx (show 1 - ξ ≤ 1 - δ by linarith)
    calc
      _ ≤ (4 : ℝ) ^ γ * x X ^ γ + (4 : ℝ) ^ γ * (2 * 1 * (16 : ℝ) ^ γ) * x X ^ (1 - ξ) :=
        wall_card_le hX hγ₀ le_rfl
      _ ≤ 4 * x X ^ (1 - δ) + 128 * x X ^ (1 - δ) := by
        have hcoeff : (4 : ℝ) ^ γ * (2 * 1 * (16 : ℝ) ^ γ) ≤ 128 := calc
          _ ≤ (4 : ℝ) * (2 * 1 * 16) := by gcongr
          _ = (128 : ℝ) := by norm_num
        exact add_le_add (mul_le_mul h4 hp (by positivity) (by norm_num))
          (mul_le_mul hcoeff hw (by positivity) (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ ∑ γ ∈ movingWalls g, ((wall X γ ξ 1).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : ((movingWalls g).biUnion (fun γ ↦ wall X γ ξ 1)).card ≤ _)
    _ ≤ ∑ _γ ∈ movingWalls g, 132 * x X ^ (1 - δ) := sum_le_sum hcard
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hC : ((movingWalls g).card : ℝ) * 132 ≤ C := by dsimp only [C]; linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

private theorem productSieve_norm_le_of_dvd {u n : ℕ} (hn : 0 < n) (hu : u ∣ n) (z H : ℝ) :
    ‖(productSieve z H u : ℂ)‖ ≤ n.divisors.card := by
  let S := (smoothDivisors z u).filter (fun q : ℕ ↦ (q : ℝ) ≤ H)
  have hS : S ⊆ n.divisors := by
    intro q hq
    exact Nat.divisors_subset_of_dvd hn.ne' hu ((Finset.mem_filter.mp ((Finset.mem_filter.mp hq).1)).1)
  change ‖((∑ q ∈ S, μ q : ℤ) : ℂ)‖ ≤ n.divisors.card
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ _q ∈ S, (1 : ℝ) := norm_sum_le_of_le _ fun q _ ↦ by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card hS)

theorem pairedFreeWeightAt_norm_le (g : Grid) (D : Table) (hD : D.Valid)
    (I : ℝ × ℝ) {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (Z : ℕ) (z H base : ℝ) :
    ‖pairedFreeWeightAt g D I X Z z H base n‖ ≤
      2 * coefficientBudget D * logScale X * (n.divisors.card : ℝ) ^ 4 := by
  let A := 2 * coefficientBudget D * logScale X
  let d : ℝ := n.divisors.card
  have hA : 0 ≤ A := mul_nonneg (by positivity [coefficientBudget_pos D])
    (zero_le_one.trans (logScale_one_le (by omega : 1 ≤ X)))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  have hscale : |Real.log (x X) / (D.scale : ℝ)| ≤ logScale X := by
    rw [abs_of_nonneg (div_nonneg hlog (Nat.cast_nonneg _))]
    exact (div_le_self hlog (Nat.one_le_cast.mpr hD)).trans (SieveRangePieces.log_x_le_L hX)
  unfold pairedFreeWeightAt
  split_ifs with hOut
  · have hcard : (n.primeFactors.card : ℝ) ≤ d := Nat.cast_le.mpr (card_le_card fun p hp ↦
      Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn.ne'⟩)
    calc
      _ ≤ ∑ _p ∈ n.primeFactors, d * (A * d ^ 2) := by
        apply norm_sum_le_of_le
        intro p hp
        have hpn := Nat.dvd_of_mem_primeFactors hp
        have hsub := Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpn)
        have hcard' : (((n / p).divisors.card : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (card_le_card hsub)
        calc
          _ ≤ ∑ _u ∈ (n / p).divisors, A * d ^ 2 := by
            apply norm_sum_le_of_le
            intro u hu
            have hud := Nat.dvd_of_mem_divisors hu
            split_ifs
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hL : 0 ≤ logScale X := zero_le_one.trans (logScale_one_le (by omega))
              have hc : |Real.log (x X) / (D.scale : ℝ)| *
                  |pairedColumn g D base p u (n / p / u)| ≤ A :=
                (mul_le_mul hscale (paired_abs_le g D base p u (n / p / u)) (abs_nonneg _) hL).trans_eq (mul_comm _ _)
              have h₁ := productSieve_norm_le_of_dvd hn (hud.trans (Nat.div_dvd_of_dvd hpn)) z H
              have h₂ := productSieve_norm_le_of_dvd hn
                ((Nat.div_dvd_of_dvd hud).trans (Nat.div_dvd_of_dvd hpn)) z H
              rw [pow_two]
              exact mul_le_mul hc (mul_le_mul h₁ h₂ (norm_nonneg _) hd) (by positivity) hA
            · simpa only [norm_zero] using mul_nonneg hA (sq_nonneg d)
          _ ≤ d * (A * d ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ ≤ d * (d * (A * d ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by dsimp only [A, d]; ring
  · simpa using mul_nonneg hA (pow_nonneg hd 4)

theorem eventually_pairedFreeWeightAt_freezing_square (g : Grid) (hg : 0 < g.denominator)
    (D : Table) (hD : D.Valid) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      ∀ (I : ℝ × ℝ) (ref : ℕ → ℝ),
        (∀ n ∈ Ioc 0 X, outputTest I n → ∃ hi : ℝ, x X / 16 ≤ ref n ∧ hi ≤ 4 * x X ∧
          (n : ℝ) ∈ Set.Ioc (ref n) hi ∧ hi - ref n ≤ x X ^ (1 - ξ) ∧ 1 < ref n ∧ (n : ℝ) < 2 * ref n) →
        ∀ (Z : ℕ) (z H : ℝ),
          L15.squareIntegral Set.univ (L16.finiteTransform X (fun n ↦
            pairedFreeWeightAt g D I X Z z H n n - pairedFreeWeightAt g D I X Z z H (ref n) n)) ≤
            C * x X ^ (1 - δ) := by
  obtain ⟨s, C, hs, hC, hCard⟩ := ds6_freezing_wall_union_card g hξ
  obtain ⟨J, hJ, hdiv⟩ := L15.divisor_count_subpower (s / 32) (by positivity)
  let B := 4 * coefficientBudget D * J ^ 4
  have hB : 0 < B := by dsimp only [B]; positivity [coefficientBudget_pos D]
  obtain ⟨N, _, hlog⟩ := ps_log_budget_of B (s / 8) 1 (by positivity)
  refine ⟨s / 2, C, by positivity, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ), Filter.eventually_ge_atTop N] with X hX hN
  intro I ref href Z z H
  let S := ((movingWalls g).biUnion (fun γ ↦ wall X γ ξ 1)).filter fun n ↦ n ∈ Ioc 0 X
  let E (n : ℕ) := pairedFreeWeightAt g D I X Z z H n n - pairedFreeWeightAt g D I X Z z H (ref n) n
  have hS : S ⊆ Ioc 0 X := fun _ hn ↦ (mem_filter.mp hn).2
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  have hcount : (S.card : ℝ) ≤ C * x X ^ (1 - s) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (hCard X hX)
  have hlog' : B * logScale X ≤ x X ^ (s / 8) := by
    simpa only [abs_of_pos hB, pow_one, L, logScale, x] using hlog X hN
  have hzero (n : ℕ) (hn : n ∈ Ioc 0 X) (hnS : n ∉ S) : E n = 0 := by
    by_cases hOut : outputTest I n
    · obtain ⟨hi, hlo, hhi, hnI, hw, h1, hh⟩ := href n hn hOut
      have hnY : n ∈ Icc 1 (Y X) := by
        obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
        unfold Y
        exact mem_Icc.mpr ⟨hn0, by omega⟩
      apply sub_eq_zero.mpr
      by_contra hne
      exact hnS (mem_filter.mpr ⟨pairedFreeWeightAt_error_support hg D I hX hnY hlo hhi hnI hw h1 hh hne, hn⟩)
    · simp [E, pairedFreeWeightAt, hOut]
  have hcoeff (n : ℕ) (hn : n ∈ S) : ‖E n‖ ≤ x X ^ (s / 4) := by
    obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp (hS hn)
    have hd : (n.divisors.card : ℝ) ≤ J * x X ^ (s / 32) :=
      (hdiv n hn₀.ne').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hnX) (by positivity)) hJ.le)
    have hA : 0 ≤ 4 * coefficientBudget D * logScale X :=
      mul_nonneg (by positivity [coefficientBudget_pos D]) (zero_le_one.trans (logScale_one_le (by omega)))
    calc
      _ ≤ ‖pairedFreeWeightAt g D I X Z z H n n‖ + ‖pairedFreeWeightAt g D I X Z z H (ref n) n‖ := norm_sub_le _ _
      _ ≤ (4 * coefficientBudget D * logScale X) * (n.divisors.card : ℝ) ^ 4 := by
        exact (add_le_add (pairedFreeWeightAt_norm_le g D hD I hX hn₀ Z z H n)
          (pairedFreeWeightAt_norm_le g D hD I hX hn₀ Z z H (ref n))).trans_eq (by ring)
      _ ≤ (4 * coefficientBudget D * logScale X) * (J * x X ^ (s / 32)) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4) hA
      _ = (B * logScale X) * x X ^ (s / 8) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
        push_cast
        rw [show s / 32 * 4 = s / 8 by ring]
        dsimp only [B]
        ring
      _ ≤ x X ^ (s / 8) * x X ^ (s / 8) := mul_le_mul_of_nonneg_right hlog' (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  calc
    _ ≤ (S.card : ℝ) * (x X ^ (s / 4)) ^ 2 :=
      squareIntegral_finiteTransform_le_support E S hS hzero hcoeff
    _ ≤ (C * x X ^ (1 - s)) * (x X ^ (s / 4)) ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le, mul_assoc, ← Real.rpow_add hx]; congr 2; push_cast; ring

#print axioms ds6Paired_productFreePart_eq
#print axioms pairedFreeWeightAt_frozen
#print axioms pairedFreeWeightAt_error_support
#print axioms ds6_freezing_wall_union_card
#print axioms pairedFreeWeightAt_norm_le
#print axioms eventually_pairedFreeWeightAt_freezing_square

end

end GoldbachT12.B1
