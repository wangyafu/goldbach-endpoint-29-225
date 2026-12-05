import GoldbachT12.Interfaces
import GoldbachT12.L15.ScaleBudgets
import Goldbach.GeneralModel
import Goldbach.ModelMajor

/-! Identifying the two Ramanujan models and transferring their estimates. -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace GoldbachT12.B1

noncomputable section

theorem ramanujanSum_eq_cast (q n : ℕ) : ramanujanSum q n = (Goldbach.ramanujanInt q n : ℝ) := by
  simp only [ramanujanSum, Goldbach.ramanujanInt, moebiusReal, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem truncatedSingularSeries_eq (R n : ℕ) :
    truncatedSingularSeries R n = Goldbach.singularTrunc R n := by
  simp only [truncatedSingularSeries, Goldbach.singularTrunc, ramanujanSum_eq_cast, moebiusReal]

theorem upstream_singularSeriesLower (R n : ℕ) (hR : 2 ≤ R) (hn : 2 ≤ n) (he : Even n) :
    1 ≤ truncatedSingularSeries R n := by
  rw [truncatedSingularSeries_eq]
  exact Goldbach.singularTrunc_ge_one hR he (by omega)

theorem ramanujanModel_eq_modelR (R n : ℕ) : ramanujanModel R n = Goldbach.modelR R n := by
  symm
  unfold Goldbach.modelR Goldbach.modelWeight ramanujanModel ramanujanSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Icc 1 R) (s' := fun q ↦ (q.gcd n).divisors)]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    unfold moebiusReal
    ring
  · intro d q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨_, hdn⟩, ⟨hq₁, hq₂⟩, hdq⟩
      exact ⟨⟨⟨hdq, hdn⟩, by
        exact (Nat.gcd_pos_of_pos_left n hq₁).ne'⟩, hq₁, hq₂⟩
    · rintro ⟨⟨⟨hdq, hdn⟩, _⟩, hq₁, hq₂⟩
      have hd₁ := Nat.pos_of_dvd_of_pos hdq hq₁
      have hd₂ := (Nat.le_of_dvd hq₁ hdq).trans hq₂
      exact ⟨⟨⟨hd₁, hd₂⟩, hdn⟩, ⟨hq₁, hq₂⟩, hdq⟩

theorem inv_totient_le_log_div {q R : ℕ} (hq : 1 ≤ q) (hR : q ≤ R) (hsq : Squarefree q) :
    (q.totient : ℝ)⁻¹ ≤ 3*(1+Real.log R) / q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : (q : ℝ)/(q.totient : ℝ) ≤ Goldbach.selbergG R := by
    rw [← Goldbach.ModelCount.sum_inv_totient_divisors q hsq, Goldbach.selbergG]
    calc
      _ = ∑ d ∈ q.divisors, ((μ d : ℤ) : ℝ)^2 / (d.totient : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hμ : ((μ d : ℤ) : ℝ)^2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hsq)
        rw [hμ, one_div]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)).trans hR⟩)
        (fun _ _ _ ↦ by positivity)
  apply (le_div_iff₀ hq').mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact hs.trans (Goldbach.ModelCount.selbergG_le R (hq.trans hR))

theorem modelWeight_log_bound (R d : ℕ) :
    |Goldbach.modelWeight R d| ≤ 3*(1+Real.log R)^2 := by
  have hlog : 0 ≤ 1+Real.log R := by linarith [Real.log_natCast_nonneg R]
  by_cases hd : d = 0
  · simp [hd, Goldbach.modelWeight]
    positivity
  by_cases hdR : d ≤ R
  · have hd₁ : 0 < d := Nat.pos_of_ne_zero hd
    let S := (Icc 1 R).filter (fun q ↦ d ∣ q)
    let f (q : ℕ) : ℝ := ((μ q : ℤ) : ℝ)*((μ (q/d) : ℤ) : ℝ)/(q.totient : ℝ)
    have hterm (q : ℕ) (hq : q ∈ S) : |f q| ≤ 3*(1+Real.log R) * (q:ℝ)⁻¹ := by
      have hqr := mem_Icc.mp (mem_filter.mp hq).1
      by_cases hsq : Squarefree q
      · have hμ (m : ℕ) : |((μ m : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
        calc
          |f q| = (|((μ q : ℤ) : ℝ)| * |((μ (q/d) : ℤ) : ℝ)|)/(q.totient : ℝ) := by
            simp [f, abs_div, abs_mul]
          _ ≤ (q.totient : ℝ)⁻¹ := by
            rw [← one_div]
            exact div_le_div_of_nonneg_right
              (mul_le_one₀ (hμ q) (abs_nonneg _) (hμ (q/d))) (by positivity)
          _ ≤ _ := by
            rw [← div_eq_mul_inv]
            exact inv_totient_le_log_div hqr.1 hqr.2 hsq
      · have hzero := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp only [f, hzero, Int.cast_zero, zero_mul, zero_div, abs_zero]
        positivity
    change |(d : ℝ) * ∑ q ∈ S, f q| ≤ 3*(1 + Real.log R)^2
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc
      _ ≤ (d : ℝ) * ∑ q ∈ S, |f q| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * ∑ q ∈ S, 3*(1+Real.log R) * (q:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg d)
      _ = (d : ℝ) * (3*(1+Real.log R) * ∑ q ∈ S, (q:ℝ)⁻¹) := by simp only [Finset.mul_sum]
      _ ≤ (d : ℝ) * (3*(1+Real.log R) * ((d:ℝ)⁻¹*(1+Real.log R))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Goldbach.ModelCount.sum_inv_multiples_le R d hd₁ hdR) (by positivity))
          (Nat.cast_nonneg d)
      _ = _ := by field_simp [Nat.cast_ne_zero.mpr hd]
  · have he : (Icc 1 R).filter (fun q ↦ d ∣ q) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
      obtain ⟨hq, hdiv⟩ := mem_filter.mp hq
      exact hdR ((Nat.le_of_dvd (mem_Icc.mp hq).1 hdiv).trans (mem_Icc.mp hq).2)
    rw [Goldbach.modelWeight, he, sum_empty, mul_zero, abs_zero]
    positivity

theorem modelWeight_logTwo_bound (R d : ℕ) (hR : 1 ≤ R) :
    |Goldbach.modelWeight R d| ≤ 12 * Real.log (2 * R)^2 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hnonneg : 0 ≤ 1 + Real.log (R : ℝ) := by linarith [Real.log_natCast_nonneg R]
  have hf : 1 + Real.log (R : ℝ) ≤ 2 * Real.log (2 * R) := by
    rw [Real.log_mul (by norm_num) hRr.ne']
    linarith [L15.log_two_ge_half, Real.log_natCast_nonneg R]
  have hp := pow_le_pow_left₀ hnonneg hf 2
  exact (modelWeight_log_bound R d).trans (by nlinarith only [hp])

theorem upstream_modelSecondMoment :
    ∃ K : ℝ, 0 < K ∧ ∀ X R : ℕ, 3 ≤ X → 1 ≤ R →
      (∑ n ∈ Icc 1 (2 * X), (ramanujanModel R n)^2) ≤
        K * ((X : ℝ) * logScale X + (R : ℝ)^2 * Real.log (2 * R)^4) := by
  refine ⟨400, by norm_num, fun X R hX hR ↦ ?_⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : 1 + Real.log (R : ℝ) ≤ logScale X + (R : ℝ)/X := by
    have he := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hRr) hXr)
    rw [Real.log_div (zero_lt_one.trans_le hRr).ne' hXr.ne'] at he
    unfold logScale
    rw [Real.log_mul (by norm_num) hXr.ne']
    linarith [L15.log_two_ge_half]
  have hlogR : (1/2 : ℝ) ≤ Real.log (2 * R) := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hRr).ne']
    linarith [L15.log_two_ge_half, Real.log_natCast_nonneg R]
  have hRpow : (R : ℝ) ≤ 16 * ((R : ℝ)^2 * Real.log (2 * R)^4) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hlogR 4
    have he := mul_le_mul_of_nonneg_left hp (sq_nonneg (R:ℝ))
    have hsq : (R:ℝ) ≤ (R:ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hRr) (zero_le_one.trans hRr)]
    nlinarith only [he, hsq]
  have hmain := Goldbach.modelL2Bound R (2*X) (12 * Real.log (2*R)^2) hR (modelWeight_logTwo_bound R · hR)
  have hnorm (n : ℕ) : ‖Goldbach.model R n‖^2 = (ramanujanModel R n)^2 := by
    simp only [Goldbach.model, Complex.norm_real, Real.norm_eq_abs, sq_abs, ramanujanModel_eq_modelR]
  simp_rw [hnorm] at hmain
  rw [Nat.cast_mul, Nat.cast_ofNat] at hmain
  have hG := Goldbach.ModelCount.selbergG_le R hR
  have hG' : (2*(X:ℝ))*Goldbach.selbergG R ≤ 6*((X:ℝ)*logScale X+(R:ℝ)) := by
    have hh := hG.trans (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 3))
    have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(X:ℝ))
    calc
      _ ≤ _ := he
      _ = _ := by field_simp [hXr.ne']; ring
  have hXL : 0 ≤ (X:ℝ)*logScale X :=
    mul_nonneg hXr.le (zero_le_one.trans (logScale_one_le (by omega)))
  nlinarith only [hmain, hG', hRpow, hXL]

theorem modelFourier_eq_expSum (w : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    modelFourier N w (α : Torus) = Goldbach.expSum (fun j ↦ (w j : ℂ)) N α := by
  unfold modelFourier Goldbach.expSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [phase, fourier_coe_apply, Goldbach.e]
  congr 1
  norm_num
  ring

theorem normalizedIntegerNumerator (a : ℤ) {q : ℕ} (hq : 0 < q) (ha : a.natAbs.Coprime q) :
    ∃ b : ℕ, b.Coprime q ∧ (b : ℤ) + (a / (q : ℤ)) * q = a := by
  let b := (a % (q : ℤ)).natAbs
  have hb : (b : ℤ) = a % q :=
    Int.natAbs_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
  have hcop : b.Coprime q := by
    have hg := Int.gcd_emod a (q : ℤ)
    rw [Int.gcd_def, Int.gcd_def, Int.natAbs_natCast] at hg
    exact hg.trans ha
  exact ⟨b, hcop, hb.symm ▸ Int.emod_add_ediv_mul a (q : ℤ)⟩

private theorem coe_rationalArc_normalized {a : ℤ} {b q : ℕ} (hq : 0 < q)
    (hb : (b : ℤ) + (a / (q : ℤ)) * q = a) (β : ℝ) :
    (((a : ℝ) / q + β : ℝ) : Torus) = (((b : ℝ) / q + β : ℝ) : Torus) := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have heq : (b : ℝ) + ((a / q : ℤ) : ℝ) * q = a := by exact_mod_cast hb
  have ht : ((a : ℝ) / q + β) = (b : ℝ) / q + β + ((a / q : ℤ) : ℝ) := by
    field_simp [hqr]
    linarith
  have hzero : (((a / q : ℤ) : ℝ) : Torus) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨a / q, by simp [zsmul_eq_mul]⟩
  rw [ht, AddCircle.coe_add, hzero, add_zero]

theorem upstream_modelMajorArc :
    ∃ K : ℝ, 0 < K ∧ ∀ (R q N : ℕ) (a : ℤ) (β : ℝ),
      1 ≤ R → 1 ≤ q → Nat.Coprime a.natAbs q → |β| ≤ 1/(2*q*R) →
      ‖modelFourier N (ramanujanModel R) (((a : ℝ)/q+β : ℝ) : Torus) -
        (if q ≤ R then (moebiusReal q/q.totient : ℝ) else 0 : ℝ) •
          modelFourier N (fun _ ↦ 1) (β : Torus)‖ ≤
        K * Real.log (2*R)^2 * (q+(R+q)*(1+Real.log q)) := by
  obtain ⟨C, hC, hsharp⟩ := Goldbach.modelMajorArcBoundSharp
  refine ⟨24*C, by positivity, fun R q N a β hR hq ha hβ ↦ ?_⟩
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  by_cases hN : N = 0
  · subst N
    simp only [modelFourier, Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), sum_empty,
      smul_zero, sub_zero, norm_zero]
    positivity
  obtain ⟨b, hcop, hb⟩ := normalizedIntegerNumerator a hq ha
  have hactual := hsharp R q b N β (12*Real.log (2*R)^2) hR hq hcop
    (by omega) (modelWeight_logTwo_bound R · hR) hβ
  rw [coe_rationalArc_normalized hq hb β, modelFourier_eq_expSum,
    modelFourier_eq_expSum, Complex.real_smul]
  have h1 : (fun j ↦ (ramanujanModel R j : ℂ)) = Goldbach.model R := by
    funext j
    simp only [ramanujanModel_eq_modelR, Goldbach.model]
  have h2 : ((if q ≤ R then moebiusReal q / q.totient else 0 : ℝ) : ℂ) =
      (if q ≤ R then Goldbach.muOverPhi q else 0) := by
    split_ifs <;> simp [moebiusReal, Goldbach.muOverPhi]
  rw [h1, h2]
  push_cast
  refine hactual.trans ?_
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : (R : ℝ) / q ≤ R := div_le_self (Nat.cast_nonneg R) hqR
  have he : (R : ℝ) / q + (R + q) * (1 + Real.log q) ≤
      2 * (q + (R + q) * (1 + Real.log q)) := by
    have hl : (R : ℝ) ≤ (R + q) * (1 + Real.log q) := by
      exact (le_add_of_nonneg_right (Nat.cast_nonneg q)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    linarith only [hd, hl, (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  calc
    _ ≤ (C * (12 * Real.log (2*R)^2)) * (2 * (q + (R + q) * (1 + Real.log q))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

#print axioms upstream_singularSeriesLower
#print axioms ramanujanModel_eq_modelR
#print axioms modelWeight_log_bound
#print axioms upstream_modelSecondMoment
#print axioms inv_totient_le_log_div
#print axioms modelFourier_eq_expSum
#print axioms normalizedIntegerNumerator
#print axioms upstream_modelMajorArc

end

end GoldbachT12.B1
