import GoldbachB1.ModelPrefix
import Goldbach.SieveRangeLevelsAuxArc
import Goldbach.SieveRangeLevelsAuxFourier
import Goldbach.PowerSavingRankRangeAuxUnit

/-! Uniform continuous prefix bounds for the unit-density model. -/

open Finset

namespace GoldbachT12.B1

theorem modelFourier_unit_eq_expSum (d N : ℕ) (α : ℝ) :
    modelFourier N (unitModel d) (α : Torus) = Goldbach.expSum (Goldbach.unitDensity d) N α := by
  rw [modelFourier_eq_expSum]
  congr 1
  funext j
  simp only [unitModel, Goldbach.unitDensity, apply_ite, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_zero]
  split_ifs <;> rfl

theorem unitModel_prefix_narrow_large {X N d : ℕ} (hX : 16 ≤ X) (hN : N ≤ 2*X)
    (hd : 1 ≤ d) (hdX : d ≤ X) (chart : NarrowFareyChart X) (α : Torus) :
    ‖modelFourier N (unitModel d) α‖ ≤
      48 * logScale X * d.divisors.card * ((X:ℝ)/chart.toFareyChart.height α) := by
  let q := chart.denominator α
  let a := chart.numerator α
  let β := chart.offset α
  let z := (a : ℝ)/q+β
  let B := chart.toFareyChart.height α
  have hq : 0 < q := chart.denominator_pos α
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨b, hcop, hb⟩ := normalizedIntegerNumerator a hq (chart.reduced α)
  let arc : Goldbach.ArcData := ⟨q, b, β, a/(q:ℤ)⟩
  have hQ : Goldbach.Q X = Nat.sqrt X := Real.nat_floor_real_sqrt_eq_nat_sqrt
  have harc : Goldbach.Arc (Goldbach.Q X) z arc := by
    refine ⟨hq, hQ ▸ chart.denominator_le α, hcop, ?_, ?_⟩
    · rw [hQ, mul_comm]
      exact chart.offset_le α
    · change (a:ℝ)/q + β = (b:ℝ)/q + β + ((a/(q:ℤ):ℤ):ℝ)
      have hc : (b:ℝ) + ((a/(q:ℤ):ℤ):ℝ)*q = a := by exact_mod_cast hb
      field_simp [hqr.ne']
      linarith only [hc]
  obtain ⟨hB₁, _, secondary, hsecondary, hlo, hhi, hnear⟩ := Goldbach.sr_second_arc_of X z arc hX harc
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hden : max (secondary.q:ℝ) (2*(N:ℝ)/secondary.q) ≤ 16*((X:ℝ)/B) := by
    have hq' : 0 < (secondary.q:ℝ) := by exact_mod_cast hsecondary.1
    apply max_le
    · change (secondary.q : ℝ) ≤ 9 * (X : ℝ) / B at hhi
      have hhi' : (secondary.q:ℝ) ≤ 9*((X:ℝ)/B) := by simpa only [mul_div_assoc] using hhi
      exact hhi'.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · have hlo' : B/4 ≤ (secondary.q:ℝ) := hlo
      have hN' : 2*(N:ℝ) ≤ 4*(X:ℝ) := by
        have h := (Nat.cast_le.mpr hN : (N:ℝ) ≤ ↑(2*X))
        push_cast at h
        linarith only [h]
      calc
        _ ≤ 4*(X:ℝ)/secondary.q := div_le_div_of_nonneg_right hN' hq'.le
        _ ≤ 4*(X:ℝ)/(B/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo'
        _ = _ := by ring
  have hscale : Goldbach.Progression.rowScale d ≤ 3*logScale X := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have h : Real.log (d:ℝ) ≤ Real.log (2*X) := by
      have hdx' : (d:ℝ) ≤ X := by exact_mod_cast hdX
      have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
      exact Real.log_le_log hd' (by linarith only [hdx', hX0])
    exact (Goldbach.Progression.rowScale_le d hd).trans (by unfold logScale; linarith only [h])
  have hF : modelFourier N (unitModel d) α = Goldbach.expSum (Goldbach.unitDensity d) N z := by
    rw [← chart.represents α]
    exact modelFourier_unit_eq_expSum _ _ _
  rw [hF]
  calc
    _ ≤ Goldbach.Progression.rowScale d * d.divisors.card *
        max (secondary.q:ℝ) (2*(N:ℝ)/secondary.q) :=
      Goldbach.PowerSavingRankRange.unit_expSum_le Goldbach.ps_interval_geom_of hd N secondary hsecondary hnear
    _ ≤ (3*logScale X*d.divisors.card)*(16*((X:ℝ)/B)) := by
      have hmax : 0 ≤ max (secondary.q:ℝ) (2*(N:ℝ)/secondary.q) :=
        (Nat.cast_nonneg _).trans (le_max_left _ _)
      have hL := logScale_one_le (show 1 ≤ X by omega)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)) hden hmax (by positivity)
    _ = _ := by ring

private theorem unitModel_prefix_trivial {X N d : ℕ} (hN : N ≤ 2*X) (hd : 1 ≤ d) (hdX : d ≤ X) (α : Torus) :
    ‖modelFourier N (unitModel d) α‖ ≤ 2*(X:ℝ)^2 := by
  have hdφ : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hDn : (d:ℝ) ≤ X := by exact_mod_cast hdX
  have hval (n : ℕ) : ‖(unitModel d n : ℂ) * phase n α‖ ≤ (X:ℝ) := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, unitModel]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (Nat.cast_nonneg d) hdφ).trans hDn
    · simpa only [abs_zero] using (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  unfold modelFourier
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ hval n).trans ?_)
  simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNX : (N : ℝ) ≤ 2*X := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_right hNX (Nat.cast_nonneg X)).trans_eq (by ring)

theorem unitModel_prefix_narrow :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (X N d : ℕ) (chart : NarrowFareyChart X) (α : Torus),
        3 ≤ X → N ≤ 2*X → 1 ≤ d → d ≤ X →
        ‖modelFourier N (unitModel d) α‖ ≤ K*(X:ℝ)^ε*((X:ℝ)/chart.toFareyChart.height α) := by
  intro ε hε
  obtain ⟨Xd, _, hdiv⟩ := Goldbach.sr_divisor_budget_of (ε/2) (half_pos hε)
  obtain ⟨Xl, _, hlog⟩ := Goldbach.ps_log_budget_of 48 (ε/2) 1 (half_pos hε)
  let T := max 16 (max Xd Xl)
  have hT : 16 ≤ T := le_max_left _ _
  have hK : (1:ℝ) ≤ 4*(T:ℝ)^2 := by
    have hTr : (16:ℝ) ≤ T := by exact_mod_cast hT
    nlinarith only [hTr, sq_nonneg ((T:ℝ)-16)]
  refine ⟨4*(T:ℝ)^2, zero_lt_one.trans_le hK, fun X N d chart α hX hN hd hdX ↦ ?_⟩
  let B := chart.toFareyChart.height α
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 := zero_lt_one.trans_le hX1
  have hB0 : 0 < B := mul_pos (Nat.cast_pos.mpr (chart.denominator_pos α)) (by positivity)
  have hratio : 0 ≤ (X:ℝ)/B := by positivity
  by_cases hXT : T ≤ X
  · have hX16 := hT.trans hXT
    have hlogX : 48 * logScale X ≤ (X:ℝ)^(ε/2) := by
      have h := hlog X ((le_max_right Xd Xl).trans ((le_max_right 16 _).trans hXT))
      simpa only [abs_of_pos (by norm_num : (0:ℝ) < 48), pow_one, Goldbach.x, Goldbach.L, logScale] using h
    have hdX' : (d.divisors.card:ℝ) ≤ (X:ℝ)^(ε/2) :=
      hdiv X ((le_max_left Xd Xl).trans ((le_max_right 16 _).trans hXT)) d hd (by omega)
    refine (unitModel_prefix_narrow_large hX16 hN hd hdX chart α).trans ?_
    calc
      _ ≤ ((X:ℝ)^(ε/2)*(X:ℝ)^(ε/2))*((X:ℝ)/B) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hlogX hdX' (Nat.cast_nonneg _) (by positivity)) hratio
      _ = (X:ℝ)^ε*((X:ℝ)/B) := by rw [← Real.rpow_add hX0, add_halves]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hK) hratio
  · have hXt : (X:ℝ) ≤ T := by exact_mod_cast (le_of_not_ge hXT)
    have hB2 : B ≤ 2*(X:ℝ) :=
      (narrowFarey_height_le_twice_sqrt (by omega) chart α).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hX1)) (by norm_num))
    have hhalf : (1/2:ℝ) ≤ (X:ℝ)/B := (le_div_iff₀ hB0).mpr (by linarith only [hB2])
    have hxpow : (1:ℝ) ≤ (X:ℝ)^ε := Real.one_le_rpow hX1 hε.le
    refine (unitModel_prefix_trivial hN hd hdX α).trans ?_
    calc
      _ ≤ 2*(T:ℝ)^2 := by gcongr
      _ = (4*(T:ℝ)^2)*(1*(1/2:ℝ)) := by ring
      _ ≤ (4*(T:ℝ)^2)*((X:ℝ)^ε*((X:ℝ)/B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hxpow hhalf (by norm_num) (by positivity)) (by positivity)
      _ = _ := by ring

#print axioms modelFourier_unit_eq_expSum
#print axioms unitModel_prefix_narrow_large
#print axioms unitModel_prefix_narrow

end GoldbachT12.B1
