import GoldbachB1.UpstreamModel
import GoldbachT12.B1.ModelProfile

/-! The geometric main term in the continuous Farey bound for model prefixes. -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace GoldbachT12.B1

theorem modelFourier_one_prefix (N X : ℕ) (hN : N ≤ 2*X) {β : ℝ} (hβ : |β| ≤ 1/2) :
    ‖modelFourier N (fun _ ↦ 1) (β : Torus)‖ ≤ 4 * X / (1+(X:ℝ)*|β|) := by
  rw [modelFourier_eq_expSum]
  let z := Goldbach.expSum (fun _ ↦ 1) N β
  have hphase (n : ℕ) : Goldbach.e ((n:ℝ)*β) = Goldbach.e β^n := by
    rw [mul_comm, Goldbach.Fourier.e_mul_nat]
  have hprod : ‖z‖ * ‖Goldbach.e β-1‖ ≤ 2 := by
    simpa only [z, Goldbach.expSum, one_mul, hphase] using
      Goldbach.ModelMajor.norm_geom_mul_le (Goldbach.e β) (Goldbach.Exc.norm_e β) N
  have hsin : 4*|β| ≤ ‖Goldbach.e β-1‖ := by
    rw [Goldbach.ModelMajor.norm_e_sub_one]
    linarith only [Goldbach.ModelMajor.two_abs_le_abs_sin_pi β hβ]
  have hweighted := (mul_le_mul_of_nonneg_left hsin (norm_nonneg z)).trans hprod
  have hlength : ‖z‖ ≤ 2*(X:ℝ) :=
    (Goldbach.Exc.norm_expSum_one_le N β).trans (by exact_mod_cast hN)
  change ‖z‖ ≤ _
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hlength, mul_le_mul_of_nonneg_right hweighted (Nat.cast_nonneg X)]

theorem moebiusOverTotient_log_bound {q : ℕ} (hq : 1 ≤ q) :
    |moebiusReal q / q.totient| ≤ 3*(1+Real.log q)/q := by
  by_cases hs : Squarefree q
  · have hμ : |moebiusReal q| = 1 := by
      unfold moebiusReal
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
    rw [abs_div, hμ, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.totient), one_div]
    exact inv_totient_le_log_div hq le_rfl hs
  · rw [moebiusReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp only [Int.cast_zero, zero_div, abs_zero]
    positivity

theorem droll_prefix_main_term {X N R : ℕ} (hX : 1 ≤ X) (hN : N ≤ 2*X)
    (chart : NarrowFareyChart X) (α : Torus) :
    let q := chart.denominator α
    let β := chart.offset α
    ‖(if q ≤ R then moebiusReal q / q.totient else 0 : ℝ) •
      modelFourier N (fun _ ↦ 1) (β : Torus)‖ ≤
      12 * logScale X * ((X:ℝ) / chart.toFareyChart.height α) := by
  let q := chart.denominator α
  let β := chart.offset α
  have hq : 1 ≤ q := chart.denominator_pos α
  have hqX : q ≤ X := (chart.denominator_le α).trans (Nat.sqrt_le_self X)
  have hβ : |β| ≤ 1/2 := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hs₁ : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa using hX)
    have hs : (1:ℝ) ≤ Nat.sqrt X := by exact_mod_cast hs₁
    have hden : (2:ℝ) ≤ (q:ℝ)*((Nat.sqrt X:ℝ)+1) := by
      nlinarith only [hs, hq', mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ (Nat.sqrt X:ℝ)+1 by positivity)]
    exact (chart.offset_le α).trans (one_div_le_one_div_of_le (by norm_num) hden)
  have hlog : 1+Real.log (q:ℝ) ≤ logScale X := by
    unfold logScale
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hqX' : (q:ℝ) ≤ X := by exact_mod_cast hqX
    have hX' : (0:ℝ) < X := by exact_mod_cast hX
    linarith only [Real.log_le_log hq' (show (q:ℝ) ≤ 2*X by linarith only [hqX', hX'])]
  change ‖(if q ≤ R then _ else _ : ℝ) • modelFourier N (fun _ ↦ 1) (β:Torus)‖ ≤ _
  have hK : 0 ≤ 12 * logScale X * ((X:ℝ)/chart.toFareyChart.height α) := by
    have hh : 0 ≤ chart.toFareyChart.height α := by unfold FareyChart.height; positivity
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (logScale_one_le hX)))
      (div_nonneg (Nat.cast_nonneg X) hh)
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (3*logScale X/q) * (4*X/(1+(X:ℝ)*|β|)) :=
        mul_le_mul ((moebiusOverTotient_log_bound hq).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) (Nat.cast_nonneg q)))
          (modelFourier_one_prefix N X hN hβ) (norm_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (logScale_one_le hX))) (Nat.cast_nonneg q))
      _ = _ := by
        change (3*logScale X/q)*(4*X/(1+(X:ℝ)*|β|)) =
          12*logScale X*((X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|β|)))
        simp only [div_eq_mul_inv, mul_inv]
        ring
  · simpa only [zero_smul, norm_zero] using hK

theorem narrowFarey_height_le_twice_sqrt {X : ℕ} (hX : 1 ≤ X)
    (chart : NarrowFareyChart X) (α : Torus) :
    chart.toFareyChart.height α ≤ 2*Real.sqrt X := by
  have hcast : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hs : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hX)
  have hsN : (Nat.sqrt X:ℝ) ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show Nat.sqrt X ^ 2 ≤ X from by simpa [pow_two] using Nat.sqrt_le X)
  have htop : Real.sqrt (X:ℝ) ≤ (Nat.sqrt X:ℝ)+1 := by
    apply le_of_lt ((Real.sqrt_lt hcast (by positivity)).mpr ?_)
    exact_mod_cast (Nat.lt_succ_sqrt' X)
  let q : ℝ := chart.denominator α
  have hq : 0 < q := Nat.cast_pos.mpr (chart.denominator_pos α)
  have hqs : q ≤ Real.sqrt X := (Nat.cast_le.mpr (chart.denominator_le α)).trans hsN
  have hm : q * |chart.offset α| ≤ (Real.sqrt (X:ℝ))⁻¹ := calc
    _ ≤ q * (1 / (q*((Nat.sqrt X:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (chart.offset_le α) hq.le
    _ = ((Nat.sqrt X:ℝ)+1)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ hs htop
  have hprod := mul_le_mul_of_nonneg_left hm hcast
  have hsquare : (X:ℝ) * (Real.sqrt (X:ℝ))⁻¹ = Real.sqrt X := by
    field_simp [hs.ne']
    exact (Real.sq_sqrt hcast).symm
  rw [hsquare] at hprod
  change q * (1+(X:ℝ)*|chart.offset α|) ≤ _
  nlinarith only [hprod, hqs]

theorem droll_model_prefix_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (X N R : ℕ) (chart : NarrowFareyChart X) (α : Torus),
      1 ≤ X → N ≤ 2*X → 1 ≤ R → 2*R ≤ Nat.sqrt X →
      ‖modelFourier N (ramanujanModel R) α‖ ≤
        K * logScale X^3 * ((X:ℝ)/chart.toFareyChart.height α) := by
  obtain ⟨C, hC, hmajor⟩ := upstream_modelMajorArc
  refine ⟨6*C+12, by positivity, fun X N R chart α hX hN hR hRarc ↦ ?_⟩
  let q := chart.denominator α
  let a := chart.numerator α
  let β := chart.offset α
  let B := chart.toFareyChart.height α
  let L := logScale X
  let M := (if q ≤ R then moebiusReal q/q.totient else 0 : ℝ) •
    modelFourier N (fun _ ↦ 1) (β : Torus)
  have hq : 1 ≤ q := chart.denominator_pos α
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hL : 1 ≤ L := logScale_one_le hX
  have hβ : |β| ≤ 1/(2*(q:ℝ)*R) := by
    refine (chart.offset_le α).trans (one_div_le_one_div_of_le (by positivity) ?_)
    have h := mul_le_mul_of_nonneg_left (show 2*(R:ℝ) ≤ (Nat.sqrt X:ℝ)+1 by
      have hc : 2*(R:ℝ) ≤ (Nat.sqrt X:ℝ) := by exact_mod_cast hRarc
      linarith only [hc]) hqpos.le
    linarith only [h]
  have herror : ‖modelFourier N (ramanujanModel R) α-M‖ ≤
      C*Real.log (2*R)^2*(q+(R+q)*(1+Real.log q)) := by
    rw [← chart.represents α]
    exact hmajor R q N a β hR hq (chart.reduced α) hβ
  have hqN : q ≤ Nat.sqrt X := chart.denominator_le α
  have hRN : R ≤ Nat.sqrt X := by omega
  have hs : (Nat.sqrt X:ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show Nat.sqrt X ^ 2 ≤ X from by simpa [pow_two] using Nat.sqrt_le X))
  have hBs : B ≤ 2*Real.sqrt X := narrowFarey_height_le_twice_sqrt hX chart α
  have hB : 0 < B := mul_pos hqpos (by positivity)
  have hXL : 0 < (X:ℝ) := by exact_mod_cast hX
  have hS : Real.sqrt (X:ℝ) ≤ 2*((X:ℝ)/B) := by
    rw [← mul_div_assoc, le_div_iff₀ hB]
    have hp := mul_le_mul_of_nonneg_left hBs (Real.sqrt_nonneg X)
    nlinarith only [hp, Real.sq_sqrt hXL.le]
  have hqL : 1 + Real.log (q:ℝ) ≤ L := by
    have hqX : (q:ℝ) ≤ X := by exact_mod_cast hqN.trans (Nat.sqrt_le_self X)
    have h := Real.log_le_log hqpos (show (q:ℝ) ≤ 2*X by linarith only [hqX, hXL])
    unfold L logScale
    linarith only [h]
  have hRlog : Real.log (2*R) ≤ L := by
    have hRX : R ≤ X := hRN.trans (Nat.sqrt_le_self X)
    have hRX' : (R:ℝ) ≤ X := by exact_mod_cast hRX
    have h := Real.log_le_log (show 0 < 2*(R:ℝ) by positivity) (show 2*(R:ℝ) ≤ 2*X by linarith only [hRX'])
    unfold L logScale
    linarith only [h]
  have hqS := (Nat.cast_le.mpr hqN : (q:ℝ) ≤ Nat.sqrt X).trans hs
  have hRS := (Nat.cast_le.mpr hRN : (R:ℝ) ≤ Nat.sqrt X).trans hs
  have h3 : (q:ℝ)+(R+q)*(1+Real.log q) ≤ 3*Real.sqrt X*L := by
    have hu := mul_le_mul (add_le_add hRS hqS) hqL
      (by linarith [Real.log_natCast_nonneg q]) (by positivity)
    nlinarith only [hu, hqS, mul_nonneg (Real.sqrt_nonneg X) (sub_nonneg.mpr hL)]
  have hlog₀ : 0 ≤ Real.log (2*(R:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*R by omega))
  have he := herror.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hRlog 2) hC.le)
      h3 (by positivity : 0 ≤ (q:ℝ)+(R+q)*(1+Real.log q)) (by positivity : 0 ≤ C*L^2))
  have hM : ‖M‖ ≤ 12*L*((X:ℝ)/B) := droll_prefix_main_term hX hN chart α
  have hnorm : ‖modelFourier N (ramanujanModel R) α‖ ≤ ‖modelFourier N (ramanujanModel R) α-M‖ + ‖M‖ :=
    norm_le_norm_sub_add _ _
  have hL3 : L ≤ L^3 := by
    have h := mul_nonneg (sub_nonneg.mpr hL) (add_nonneg (sq_nonneg L) (zero_le_one.trans hL))
    nlinarith only [h]
  have hM' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by norm_num : (0:ℝ) ≤ 12))
    (div_nonneg hXL.le hB.le)
  have he' := mul_le_mul_of_nonneg_left hS
    (mul_nonneg (show 0 ≤ 3*C by positivity) (pow_nonneg (zero_le_one.trans hL) 3))
  change ‖modelFourier N (ramanujanModel R) α‖ ≤ (6*C+12)*L^3*((X:ℝ)/B)
  nlinarith only [hnorm, he, hM, hM', he']

theorem droll_model_profile_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (X N R : ℕ) (chart : NarrowFareyChart X) (α : Torus) (ρ : ℕ → ℝ),
      1 ≤ N → N ≤ 2*X → 1 ≤ R → 2*R ≤ Nat.sqrt X →
      ‖modelFourier N (fun n ↦ ρ n*ramanujanModel R n) α‖ ≤
        profileBV N ρ * (K * logScale X^3 * ((X:ℝ)/chart.toFareyChart.height α)) := by
  obtain ⟨K, hK, hp⟩ := droll_model_prefix_bound
  refine ⟨K, hK, fun X N R chart α ρ hN hNX hR hRarc ↦ ?_⟩
  refine modelFourier_mul_profile_bound N ρ (ramanujanModel R) α hN fun j hj ↦ ?_
  exact hp X j R chart α (by omega) ((mem_Icc.mp hj).2.trans hNX) hR hRarc

#print axioms modelFourier_one_prefix
#print axioms moebiusOverTotient_log_bound
#print axioms droll_prefix_main_term
#print axioms narrowFarey_height_le_twice_sqrt
#print axioms droll_model_prefix_bound
#print axioms droll_model_profile_bound

end GoldbachT12.B1
