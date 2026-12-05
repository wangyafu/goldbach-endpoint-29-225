import GoldbachT12.L15.ScaleBudgets

/-! Removing the low arcs and the part controlled by the Farey envelope. -/

open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def amplitudeEnvelope {X : ℕ} (chart : FareyChart X) (K e : ℝ) (α : Torus) : ℝ :=
  K * (X : ℝ)^e * ((X : ℝ) / chart.height α)

def usefulSpectrum {X : ℕ} (p : ProbabilityWeight) (σ ρ K e : ℝ) (chart : FareyChart X)
    (F : Torus → ℂ) : Set Torus :=
  S' p σ ρ chart ∩ {α | 2 * amplitudeEnvelope chart K e α < ‖F α‖}

theorem usefulSpectrum_measurable {X : ℕ} (p : ProbabilityWeight) (σ ρ K e : ℝ)
    (chart : FareyChart X) {F : Torus → ℂ} (hF : Measurable F) :
    MeasurableSet (usefulSpectrum p σ ρ K e chart F) :=
  (measurableSet_upper_spectrum p σ ρ chart).inter
    (measurableSet_lt (measurable_const.mul (measurable_const.mul
      (measurable_const.div (farey_height_measurable chart)))) hF.norm)

theorem usefulSpectrum_dominates {X : ℕ} (p : ProbabilityWeight) (σ ρ K e : ℝ) (chart : FareyChart X)
    (F Fd : Torus → ℂ) (h : ∀ α, (X : ℝ)^ρ ≤ chart.height α →
      ‖F α - Fd α‖ ≤ amplitudeEnvelope chart K e α) {α : Torus}
    (hα : α ∈ usefulSpectrum p σ ρ K e chart F) : ‖F α‖ ≤ 2 * ‖Fd α‖ := by
  have htri := norm_add_le (F α - Fd α) (Fd α)
  rw [sub_add_cancel] at htri
  have h1 := h α hα.1.2
  have h2 : 2 * amplitudeEnvelope chart K e α < ‖F α‖ := hα.2
  linarith

theorem envelope_piece_square_le_scaled {X : ℕ} (hX : 3 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ ν C K e ε D₀ s : ℝ}
    (hD₀ : 0 ≤ D₀) (hν : 2 * e + s + 2 * ε ≤ ν) (hρ : 2 * e + s + 4 * ε ≤ ρ)
    (hσ₀ : 0 < σ) (hsigma : (σ^2)⁻¹ ≤ logScale X^(2*C) * (X:ℝ)^s)
    (hp : p.squareMass ≤ (X : ℝ)^(-ν))
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D₀ * (X : ℝ)^(2 * ε))
    (hlog : logScale X ^ (3 * C + 4) ≤ (X : ℝ)^(2 * ε)) {F : Torus → ℂ}
    (hF : MemLp F 2 haar) (hFm : Measurable F) :
    squareIntegral (S' p σ ρ chart.toFareyChart \ usefulSpectrum p σ ρ K e chart.toFareyChart F) F ≤
      2304 * K^2 * (1 + D₀) * X * logScale X ^ (-C - 2) := by
  let L := logScale X
  let c := chart.toFareyChart
  let V := S' p σ ρ c \ usefulSpectrum p σ ρ K e c F
  let G (α : Torus) := ((X : ℝ) / c.height α)^2
  let W₀ := 4 * K^2 * (X : ℝ)^(2 * e)
  have hX1 : 1 ≤ X := by omega
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXp : 0 < (X : ℝ) := zero_lt_one.trans_le hXr
  have hL1 := logScale_one_le hX1
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hD : 0 ≤ D₀ * (X : ℝ)^(2 * ε) := by positivity
  have hU : MeasurableSet V := (measurableSet_upper_spectrum p σ ρ c).diff
    (usefulSpectrum_measurable p σ ρ K e c hFm)
  have hG₀ (α : Torus) : 0 ≤ G α := sq_nonneg _
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hGi : Integrable G haar := by
    refine (integrable_const ((X : ℝ)^2)).mono'
      ((measurable_const.div (farey_height_measurable c)).pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun α ↦ ?_
    change ‖G α‖ ≤ _
    rw [Real.norm_of_nonneg (hG₀ α)]
    exact pow_le_pow_left₀ (div_nonneg hXp.le (zero_le_one.trans (farey_height_ge_one c α)))
      (div_le_self hXp.le (farey_height_ge_one c α)) 2
  have hdom (α : Torus) (hα : α ∈ V) : ‖F α‖^2 ≤ W₀ * G α := by
    have hbound : ‖F α‖ ≤ 2 * amplitudeEnvelope c K e α :=
      le_of_not_gt (fun hh ↦ hα.2 ⟨hα.1, hh⟩)
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq ?_
    dsimp [W₀, G, amplitudeEnvelope]
    rw [show (2 * e) = e + e by ring, Real.rpow_add hXp]
    ring
  have henv := integral_farey_envelope hX1 chart p (ρ := ρ) hσ₀ hD hdiv
  have hdyad : (Nat.log 2 (3 * X) : ℝ) + 1 ≤ 6 * L := by
    have hx : (3 : ℝ) ≤ X := by exact_mod_cast hX
    have hh : ((3 * X : ℕ) : ℝ) ≤ (X : ℝ)^2 := by push_cast; nlinarith
    exact (add_le_add_left (by exact_mod_cast Nat.log_le_clog 2 (3 * X) :
      (Nat.log 2 (3 * X) : ℝ) ≤ (Nat.clog 2 (3 * X) : ℝ)) 1).trans
      (clog_le_logScale hX1 (by omega) hh)
  have hdecay : (X : ℝ)^(2 * e+s) * ((X : ℝ)^(-ν) + D₀ * (X : ℝ)^(2 * ε) / (X : ℝ)^ρ) ≤
      (1 + D₀) * (X : ℝ)^(-2 * ε) := by
    rw [mul_add, ← Real.rpow_add hXp]
    have hfirst := Real.rpow_le_rpow_of_exponent_le hXr (show 2*e + s + -ν ≤ -2*ε by linarith)
    have heq : (X : ℝ)^(2*e+s) * (D₀ * (X : ℝ)^(2*ε) / (X : ℝ)^ρ) = D₀ * (X : ℝ)^(2*e+s+2*ε-ρ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hXp.le]
      calc
        _ = D₀ * ((X : ℝ)^(2*e+s) * (X : ℝ)^(2*ε) * (X : ℝ)^(-ρ)) := by ring
        _ = _ := by rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, sub_eq_add_neg]
    rw [heq, add_mul, one_mul]
    exact add_le_add hfirst (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXr (by linarith)) hD₀)
  have hlogs : L^(2*C+2) * (X : ℝ)^(-2*ε) ≤ L^(-C-2) := by
    rw [show -2*ε = -(2*ε) by ring, Real.rpow_neg hXp.le]
    have hi := (inv_le_inv₀ (Real.rpow_pos_of_pos hXp (2*ε))
      (Real.rpow_pos_of_pos hLp (3*C+4))).mpr hlog
    calc
      _ ≤ L^(2*C+2) * (L^(3*C+4))⁻¹ := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg hLp.le, ← Real.rpow_add hLp, show 2*C+2 + -(3*C+4) = -C-2 by ring]
  change squareIntegral V F ≤ _
  calc
    _ ≤ ∫ α in V, W₀ * G α ∂haar := setIntegral_mono_on (hF.integrable_norm_pow (by decide)).integrableOn
      (hGi.const_mul W₀).integrableOn hU hdom
    _ ≤ W₀ * ∫ α in S' p σ ρ c, G α ∂haar := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hGi.integrableOn
        (Filter.Eventually.of_forall hG₀) Set.sdiff_subset.eventuallyLE) hW₀
    _ ≤ W₀ * (16 * (6 * L)^2 * (L^(2*C) * (X:ℝ)^s) * X * ((X : ℝ)^(-ν) +
        (D₀ * (X : ℝ)^(2 * ε)) / (X : ℝ)^ρ)) := by
      refine mul_le_mul_of_nonneg_left (henv.trans ?_) hW₀
      have hh : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      gcongr
    _ = (2304 * K^2 * X) * (L^(2*C+2) * ((X : ℝ)^(2*e+s) *
        ((X : ℝ)^(-ν) + (D₀ * (X : ℝ)^(2*ε)) / (X : ℝ)^ρ))) := by
      dsimp only [W₀]
      rw [Real.rpow_add hLp, Real.rpow_two, Real.rpow_add hXp]
      ring
    _ ≤ (2304 * K^2 * X) * (L^(2*C+2) * ((1+D₀) * (X : ℝ)^(-2*ε))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by positivity)
    _ = (2304 * K^2 * (1 + D₀) * X) * (L^(2*C+2) * (X : ℝ)^(-2*ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogs (by positivity)

theorem envelope_piece_square_le {X : ℕ} (hX : 3 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ ν C K e ε D₀ : ℝ}
    (_hC : 1 ≤ C) (_hK : 0 ≤ K) (_hε : 0 < ε) (hD₀ : 0 ≤ D₀)
    (hν : 2 * e + 2 * ε ≤ ν) (hρ : 2 * e + 4 * ε ≤ ρ)
    (hσ : logScale X ^ (-C) ≤ σ) (hp : p.squareMass ≤ (X : ℝ)^(-ν))
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D₀ * (X : ℝ)^(2 * ε))
    (hlog : logScale X ^ (3 * C + 4) ≤ (X : ℝ)^(2 * ε)) {F : Torus → ℂ}
    (hF : MemLp F 2 haar) (hFm : Measurable F) :
    squareIntegral (S' p σ ρ chart.toFareyChart \ usefulSpectrum p σ ρ K e chart.toFareyChart F) F ≤
      2304 * K^2 * (1 + D₀) * X * logScale X ^ (-C - 2) := by
  have hL := zero_lt_one.trans_le (logScale_one_le (show 1 ≤ X by omega))
  exact envelope_piece_square_le_scaled hX chart p (s := 0) hD₀ (by simpa only [add_zero] using hν)
    (by simpa only [add_zero] using hρ) ((Real.rpow_pos_of_pos hL _).trans_le hσ)
    (by simpa only [Real.rpow_zero, mul_one] using inverse_square_threshold hL hσ) hp hdiv hlog hF hFm

#print axioms usefulSpectrum_dominates
#print axioms envelope_piece_square_le
#print axioms envelope_piece_square_le_scaled

end
end L15
end GoldbachT12
