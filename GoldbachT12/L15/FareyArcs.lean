import GoldbachT12.L15.RationalSamples
import GoldbachT12.L15.Schur
import Mathlib.MeasureTheory.Group.Integral

/-! Comparing circle arcs with real intervals at a common rational denominator. -/

open scoped BigOperators
open Filter MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def centeredArc (t : Torus) (w : ℝ) : Set Torus := {x | ‖x - t‖ ≤ w}

theorem measurableSet_centeredArc (t : Torus) (w : ℝ) : MeasurableSet (centeredArc t w) :=
  (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

theorem integral_centeredArc_le (t : Torus) (w : ℝ) {f : Torus → ℝ} (hf : Continuous f)
    (h₀ : ∀ α, 0 ≤ f α) :
    ∫ x in centeredArc t w, f x ∂haar ≤ ∫ x in Set.Icc (-w) w, f (t + (x : Torus)) := by
  let T : Set ℝ := Set.Ioc (-(1 / 2)) (-(1 / 2) + 1)
  let g := (centeredArc t w).indicator f
  let F (x : ℝ) := f (t + (x : Torus))
  have hF : Continuous F := hf.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ)))
  have hI : IntegrableOn F (Set.Icc (-w) w) volume := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hm : MeasurableSet (centeredArc t w) := measurableSet_centeredArc t w
  rw [← integral_indicator hm]
  change (∫ x, g x ∂haar) ≤ _
  rw [← integral_add_left_eq_self g t]
  have hv : (volume : Measure Torus) = haar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [haar]
  rw [← hv, ← AddCircle.integral_preimage (T := (1 : ℝ)) (-(1 / 2)) (fun x ↦ g (t + x))]
  have hel (x : ℝ) (hx : x ∈ T) : g (t + (x : Torus)) = (Set.Icc (-w) w).indicator F x := by
    have hx' : |x| ≤ |(1 : ℝ)| / 2 := by
      have hh : -(1 / 2 : ℝ) < x ∧ x ≤ -(1 / 2 : ℝ) + 1 := hx
      rw [abs_one, abs_le]
      constructor <;> linarith
    have hxnorm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hx'
    have hi : t + (x : Torus) ∈ centeredArc t w ↔ x ∈ Set.Icc (-w) w := by
      change ‖t + (x : Torus) - t‖ ≤ w ↔ _
      rw [add_sub_cancel_left, hxnorm]
      exact abs_le
    by_cases h : x ∈ Set.Icc (-w) w
    · rw [Set.indicator_of_mem h]
      exact Set.indicator_of_mem (hi.mpr h) f
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_of_notMem (fun hh ↦ h (hi.mp hh)) f
  change (∫ x in T, g (t + (x : Torus))) ≤ _
  rw [setIntegral_congr_fun measurableSet_Ioc hel, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  exact setIntegral_mono_set hI (Eventually.of_forall (fun x ↦ h₀ _)) Set.inter_subset_left.eventuallyLE

private theorem rationalPoint_emod (b : ℤ) {q : ℕ} (hq : q ≠ 0) :
    rationalPoint (b % (q : ℤ)) q = rationalPoint b q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h₁ := Int.emod_add_mul_ediv b (q : ℤ)
  have h₂ : (b : ℝ) / q = (((b % (q : ℤ)) : ℤ) : ℝ) / q + ((b / (q : ℤ) : ℤ) : ℝ) := by
    have hh : (((b % (q : ℤ)) : ℤ) : ℝ) + (q : ℝ) * ((b / (q : ℤ) : ℤ) : ℝ) = b := by
      exact_mod_cast h₁
    field_simp
    linarith
  unfold rationalPoint
  rw [h₂, AddCircle.coe_add]
  have hy : (((b / (q : ℤ) : ℤ) : ℝ) : Torus) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨_, by rw [zsmul_eq_mul, mul_one]⟩
  rw [hy, add_zero]

theorem chart_arc_mem {X Q : ℕ} {H : ℝ} (hX : 0 < X) (hQ : 0 < Q) (chart : FareyChart X)
    (α : Torus) (hq : chart.denominator α ∈ Finset.Ico Q (2 * Q)) (hH : chart.height α ≤ H) :
    ∃ q ∈ Finset.Ico Q (2 * Q), ∃ b ∈ Finset.range q,
      α ∈ centeredArc (rationalPoint b q) (H / ((Q : ℝ) * X)) := by
  let q := chart.denominator α
  let a := chart.numerator α
  have hq₀ : 0 < q := chart.denominator_pos α
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hm₀ : 0 ≤ a % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq₀.ne')
  have hm₁ : a % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq₀)
  let b := (a % (q : ℤ)).toNat
  refine ⟨q, hq, b, Finset.mem_range.mpr (show b < q by dsimp [b]; omega), ?_⟩
  have hb : (b : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hm₀
  have hrep : rationalPoint b q + (chart.offset α : Torus) = α := by
    rw [hb, rationalPoint_emod _ hq₀.ne', rationalPoint, ← AddCircle.coe_add]
    exact chart.represents α
  have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hq).1
  have hβ : |chart.offset α| ≤ H / ((Q : ℝ) * X) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hβ' := mul_le_mul_of_nonneg_right hqQ (show 0 ≤ (X : ℝ) * |chart.offset α| by positivity)
    have hEq : chart.height α = (q : ℝ) * (1 + X * |chart.offset α|) := rfl
    linarith only [hEq, hH, hβ', hq'.le]
  change ‖α - rationalPoint b q‖ ≤ _
  rw [← hrep, add_sub_cancel_left]
  exact (by simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (m := chart.offset α)) :
    ‖(chart.offset α : Torus)‖ ≤ |chart.offset α|).trans hβ

#print axioms integral_centeredArc_le
#print axioms chart_arc_mem

end
end L15
end GoldbachT12
