import GoldbachT12.L22.RankinMoment
import GoldbachT12.L22.PrimeSums
import GoldbachT12.L16_PrimeStopping
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Convex interpolation of the tilted Euler product and the uniform logarithmic moment bound. -/

open scoped BigOperators
open Filter

namespace GoldbachT12.L22

open L16

noncomputable section

private theorem convex_exp_interpolation {u v δ : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (δ*u) ≤ 1 + u/v * (Real.exp (δ*v)-1) := by
  have h0 : 0 ≤ u/v := div_nonneg hu hv.le
  have h1 : u/v ≤ 1 := (div_le_one hv).mpr huv
  have h := @convexOn_exp.2 0 (Set.mem_univ _) (δ*v) (Set.mem_univ _) (1-u/v) (u/v)
    (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show u/v*(δ*v)=δ*u by field_simp] at h
  linarith only [h]

theorem tilted_prime_sum_le {z δ : ℝ} (hz : 2 ≤ z) (hδ : 0 ≤ δ) :
    ∑ p ∈ primesBelow z, (p:ℝ)^(δ-1) ≤
      4*(Real.log (1+Real.log z) - Real.log (Real.log 2) + Real.exp (δ*Real.log z)) := by
  have hz0 : 0 < z := by linarith
  have hlog : 0 < Real.log z := Real.log_pos (by linarith)
  let F := (Real.exp (δ*Real.log z)-1)/Real.log z
  have hF : 0 ≤ F := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ hlog.le))) hlog.le
  calc
    _ ≤ ∑ p ∈ primesBelow z, ((p:ℝ)⁻¹ + F * (Real.log p / (p:ℝ))) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hprime,hz'⟩ := mem_primesBelow.mp hp
      have hpp : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hpl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      have h := convex_exp_interpolation (δ := δ) hlog hpl (Real.log_le_log hpp hz'.le)
      have hw := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hpp.le)
      rw [Real.rpow_sub hpp, Real.rpow_one, Real.rpow_def_of_pos hpp, mul_comm (Real.log (p:ℝ)) δ,
        div_eq_mul_inv]
      refine hw.trans_eq ?_
      dsimp only [F]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine (add_le_add (prime_reciprocal_le hz) (mul_le_mul_of_nonneg_left (prime_log_reciprocal_le hz) hF)).trans_eq ?_
      dsimp only [F]
      field_simp
      ring

def tiltConstant : ℝ := 4*(2+|Real.log (Real.log 2)|)

theorem tilted_prime_sum_uniform {z δ L : ℝ} (hz : 2 ≤ z) (hδ : 0 ≤ δ) (hL : Real.exp 1 ≤ L)
    (hzL : 1+Real.log z ≤ L) (hδz : δ*Real.log z ≤ Real.log (Real.log L)) :
    ∑ p ∈ primesBelow z, (p:ℝ)^(δ-1) ≤ tiltConstant * Real.log L := by
  have hlog : 1 ≤ Real.log L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have ha := Real.log_le_log (show 0 < 1+Real.log z by linarith [Real.log_pos (show 1 < z by linarith)]) hzL
  have hh := Real.exp_le_exp.mpr hδz
  rw [Real.exp_log (by linarith : 0 < Real.log L)] at hh
  refine (tilted_prime_sum_le hz hδ).trans ?_
  unfold tiltConstant
  nlinarith [neg_abs_le (Real.log (Real.log 2)), mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log (Real.log 2)))]

theorem uniform_longDivisorMoment (m : ℕ) (hm : 0 < m) {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 2 ≤ z →
      Real.log z ≤ c * Real.log X * Real.log (Real.log (logScale X)) / Real.log (logScale X) →
      ∑ n ∈ Finset.Ioc 0 X, (longDivisorCount z ((X:ℝ)^r) n : ℝ)^m ≤ (X:ℝ) * logScale X^(-B) := by
  let C₀ := (2:ℝ)^m*tiltConstant
  have hC₀ : 0 ≤ C₀ := by unfold C₀ tiltConstant; positivity
  let a := (B+C₀+1)/r
  have ha : 0 < a := by positivity
  let c := min 1 a⁻¹
  have hc : 0 < c := lt_min (by norm_num) (inv_pos.mpr ha)
  refine ⟨c,hc,?_⟩
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (Real.exp 1))
  filter_upwards [hlarge, eventually_ge_atTop (1:ℕ)] with X hlarge hX
  intro z hz hzr
  let L := logScale X
  have hXL := logScale_log_ge hX
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hXlog1 : Real.exp 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
  have hLexp : Real.exp 1 ≤ L := by linarith
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hLexp
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hLexp
  have hlogX : 0 < Real.log (X:ℝ) := (Real.exp_pos _).trans_le hXlog1
  have hlogL : 1 ≤ Real.log L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLexp
  have hv : 0 ≤ Real.log (Real.log L) := Real.log_nonneg hlogL
  have hv' : Real.log (Real.log L) ≤ Real.log L := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log L)]
  let δ := a * Real.log L / Real.log X
  have hδ : 0 ≤ δ := by positivity
  have hzr' : Real.log z ≤ c * Real.log X * (Real.log (Real.log L) / Real.log L) := by
    simpa only [mul_div_assoc] using hzr
  have hzL : 1 + Real.log z ≤ L := by
    have hh : Real.log (Real.log L) / Real.log L ≤ 1 := (div_le_one (by linarith)).mpr hv'
    have hc' : c ≤ 1 := min_le_left _ _
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hc' hlogX.le) hh
      (div_nonneg hv (by linarith)) (by positivity : 0 ≤ 1*Real.log X)
    linarith [hzr'.trans h]
  have hδz : δ * Real.log z ≤ Real.log (Real.log L) := by
    calc
      _ ≤ δ * (c * Real.log X * (Real.log (Real.log L) / Real.log L)) := mul_le_mul_of_nonneg_left hzr' hδ
      _ = (a*c) * Real.log (Real.log L) := by dsimp only [δ]; field_simp
      _ ≤ _ := by
        have hc' : c ≤ a⁻¹ := min_le_right _ _
        have hh : a*c ≤ 1 := (mul_le_mul_of_nonneg_left hc' ha.le).trans_eq (mul_inv_cancel₀ ha.ne')
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hv
  have hprod : (∏ p ∈ primesBelow z, (1+(2:ℝ)^m*(p:ℝ)^(δ-1))) ≤ L^C₀ := by
    refine (Real.prod_one_add_le_exp_sum _ (fun p ↦ by positivity)).trans ?_
    rw [Real.rpow_def_of_pos hL0, mul_comm (Real.log L) C₀]
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    unfold C₀
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tilted_prime_sum_uniform hz hδ hLexp hzL hδz) (by positivity)
  have hb : ((X:ℝ)^r)^(-δ) = L^(-(B+C₀+1)) := by
    rw [← Real.rpow_mul hX0.le, Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hL0]
    congr 1
    dsimp only [δ,a]
    field_simp
  refine (rankin_longDivisorMoment X m (Real.rpow_pos_of_pos hX0 _) hm hδ).trans ?_
  calc
    _ ≤ (X:ℝ) * ((X:ℝ)^r)^(-δ) * L^C₀ := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (X:ℝ)*L^(-B-1) := by rw [hb, mul_assoc, ← Real.rpow_add hL0]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hX0.le

#print axioms tilted_prime_sum_le
#print axioms tilted_prime_sum_uniform
#print axioms uniform_longDivisorMoment

end
end GoldbachT12.L22
