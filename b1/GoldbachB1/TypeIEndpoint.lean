import GoldbachT12.Endpoint.TypeIClosure
import GoldbachT12.L15.PrimeDivisors

/-! Uniform Type I savings once a DS6 multiplier lies strictly inside the wall. -/

open MeasureTheory

namespace GoldbachT12.B1

/-- The power saving is uniform over all probability weights, including those
from tuples of growing order. The input envelope uses the clipped multiplier
exponent `u`, and the mass hypothesis is already normalized by the threshold. -/
theorem typeI_strictEndpoint_square {u t ρ s : ℝ}
    (hu : 2 * u < 1 + t) (ht : 0 < t) (hsρ : s < ρ) :
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ {X : ℕ}, 1 ≤ X →
      ∀ (chart : WideFareyChart X) (p : ProbabilityWeight) {σ K : ℝ},
        0 < σ → 0 ≤ K → p.HasSpanAtMost ((X : ℝ) ^ 2) →
        (σ ^ 2)⁻¹ ≤ (X : ℝ) ^ s → (σ ^ 2)⁻¹ * p.squareMass ≤ (X : ℝ) ^ (-t) →
        ∀ {F : Torus → ℂ}, MemLp F 2 haar →
        (∀ α ∈ S' p σ ρ chart.toFareyChart,
          ‖F α‖ ≤ K * (X : ℝ) ^ e * ((X : ℝ) ^ u + (X : ℝ) / chart.toFareyChart.height α)) →
        L15.squareIntegral (S' p σ ρ chart.toFareyChart) F ≤
          C * K ^ 2 * ((Nat.log 2 (3 * X) : ℝ) + 1) ^ 2 * (X : ℝ) ^ (1 - e) := by
  let a := min (1 + t - 2 * u) (min t (ρ - s))
  have ha : 0 < a := lt_min (by linarith) (lt_min ht (sub_pos.mpr hsρ))
  have hau : a ≤ 1 + t - 2 * u := min_le_left ..
  have hat : a ≤ t := (min_le_right ..).trans (min_le_left ..)
  have haρ : a ≤ ρ - s := (min_le_right ..).trans (min_le_right ..)
  let e := a / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D, hD, hdiv⟩ := L15.divisor_count_subpower (e / 2) (half_pos he)
  refine ⟨e, 34 + 32 * D, he, by positivity, ?_⟩
  intro X hX chart p σ K hσ hK hspan hσpow hmass F hF hpoint
  let x : ℝ := X
  let L := ((Nat.log 2 (3 * X) : ℝ) + 1) ^ 2
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 1 ≤ L := one_le_pow₀
    (by linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (3 * X))])
  have hpairs : ∀ i ∈ p.coeff.support, ∀ j ∈ p.coeff.support, i ≠ j →
      ((i - j).natAbs.divisors.card : ℝ) ≤ D * x ^ e := by
    intro i hi j hj hij
    have hp := L15.support_difference_bound p hspan hi hj
    have hn := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hij)
    refine (hdiv _ hn).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    calc
      _ ≤ (x ^ (2 : ℝ)) ^ (e / 2) := by
        rw [Real.rpow_two]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hp (half_pos he).le
      _ = x ^ e := by rw [← Real.rpow_mul hx₀.le]; congr 1; ring
  have hfirst : (x ^ u) ^ 2 * ((σ ^ 2)⁻¹ * p.squareMass) ≤ x ^ (2 * u - t) := by
    calc
      _ ≤ (x ^ u) ^ 2 * x ^ (-t) := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
      _ = _ := by rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]; congr 1; push_cast; ring
  have hsecond : (σ ^ 2)⁻¹ * x * (p.squareMass + D * x ^ e / x ^ ρ) ≤
      x ^ (1 - t) + D * x ^ (1 + s + e - ρ) := by
    have hm := mul_le_mul_of_nonneg_left hmass hx₀.le
    have hd := mul_le_mul_of_nonneg_right hσpow (show 0 ≤ x * (D * x ^ e / x ^ ρ) by positivity)
    rw [show (σ ^ 2)⁻¹ * x * (p.squareMass + D * x ^ e / x ^ ρ) =
      x * ((σ ^ 2)⁻¹ * p.squareMass) + (σ ^ 2)⁻¹ * (x * (D * x ^ e / x ^ ρ)) by ring]
    refine (add_le_add hm hd).trans_eq ?_
    calc
      _ = x ^ (1 : ℝ) * x ^ (-t) + D * (x ^ (1 : ℝ) * x ^ s * (x ^ e / x ^ ρ)) := by
        simp only [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
          ← Real.rpow_add hx₀]; congr 2; ring_nf
  have hexp (v : ℝ) (hv : 2 * e + v ≤ 1 - e) : (x ^ e) ^ 2 * x ^ v ≤ x ^ (1 - e) := by
    rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [hv]
  have hu' := hexp (2 * u - t) (by dsimp [e]; linarith only [ha, hau])
  have ht' := hexp (1 - t) (by dsimp [e]; linarith only [ha, hat])
  have hρ' := hexp (1 + s + e - ρ) (by dsimp [e]; linarith only [ha, haρ])
  calc
    _ ≤ 2 * (K * x ^ e) ^ 2 * ((x ^ u) ^ 2 * ((σ ^ 2)⁻¹ * p.squareMass) +
        16 * L * (σ ^ 2)⁻¹ * x * (p.squareMass + D * x ^ e / x ^ ρ)) :=
      Endpoint.typeI_squareIntegral_of_envelope hX chart p hσ (by positivity) hpairs hF hpoint
    _ ≤ 2 * (K * x ^ e) ^ 2 * (x ^ (2 * u - t) + 16 * L * (x ^ (1 - t) + D * x ^ (1 + s + e - ρ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_assoc (16 * L), mul_assoc (16 * L)]
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (by positivity))
    _ = 2 * K ^ 2 * ((x ^ e) ^ 2 * x ^ (2 * u - t) +
        16 * L * ((x ^ e) ^ 2 * x ^ (1 - t) + D * ((x ^ e) ^ 2 * x ^ (1 + s + e - ρ)))) := by ring
    _ ≤ 2 * K ^ 2 * (L * x ^ (1 - e) + 16 * L * (x ^ (1 - e) + D * x ^ (1 - e))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact hu'.trans (le_mul_of_one_le_left (by positivity) hL)
      · exact mul_le_mul_of_nonneg_left
          (add_le_add ht' (mul_le_mul_of_nonneg_left hρ' hD.le)) (by positivity)
    _ = (34 + 32 * D) * K ^ 2 * L * x ^ (1 - e) := by ring

#print axioms typeI_strictEndpoint_square

end GoldbachT12.B1
