import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed cubature and outward rounding for simplex mass certificates. -/

open MeasureTheory
open scoped BigOperators

namespace GoldbachT12.T12

theorem inverse_midpoint_geometric_error {x c ρ : ℝ} (hc : 0 < c) (hρ : ρ < 1)
    (hx : |1-x/c| ≤ ρ) (n : ℕ) :
    |x⁻¹-c⁻¹*(∑ j ∈ Finset.range n, (1-x/c)^j)| ≤ c⁻¹ * (ρ^n/(1-ρ)) := by
  let u := 1-x/c
  have huρ : |u| ≤ ρ := hx
  have hu : 0 < 1-u := by linarith [le_abs_self u]
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans huρ
  have he : x = c*(1-u) := by dsimp [u]; field_simp; ring
  have hseries : (1-u)⁻¹-(∑ j ∈ Finset.range n, u^j) = u^n/(1-u) := by
    have h := geom_sum_mul_neg u n
    field_simp [hu.ne']
    linarith only [h]
  change |x⁻¹-c⁻¹*(∑ j ∈ Finset.range n, u^j)| ≤ _
  rw [he,mul_inv,← mul_sub,hseries,abs_mul,abs_of_pos (inv_pos.mpr hc),abs_div,abs_pow,abs_of_pos hu]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  calc
    _ ≤ ρ^n/(1-u) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) huρ _) hu.le
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hρ0 _) (by linarith) (by linarith [le_abs_self u])

theorem signed_cubature_error_ae {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f P : α → ℝ} (hf : Integrable f μ) (hP : Integrable P μ)
    (I : Finset ι) (node : ι → α) (weight estimate : ι → ℝ) {ε η : ℝ}
    (happrox : ∀ᵐ x ∂μ, |f x-P x| ≤ ε)
    (happroxNodes : ∀ i ∈ I, |f (node i)-P (node i)| ≤ ε)
    (hexact : ∫ x, P x ∂μ = ∑ i ∈ I, weight i*P (node i))
    (hnode : ∀ i ∈ I, |f (node i)-estimate i| ≤ η) :
    |(∫ x, f x ∂μ) - ∑ i ∈ I, weight i*estimate i| ≤
      (1+∑ i ∈ I, |weight i|)*ε+(∑ i ∈ I, |weight i|)*η := by
  have h₁ : |(∫ x, f x ∂μ)-(∫ x, P x ∂μ)| ≤ ε := by
    rw [← integral_sub hf hP]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ _x, ε ∂μ := integral_mono_ae (hf.sub hP).abs (integrable_const _) happrox
      _ = _ := by simp
  have hadd (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (a-b) (b-c)
  have h₂ : |(∫ x, P x ∂μ)-∑ i ∈ I, weight i*estimate i| ≤ (∑ i ∈ I, |weight i|)*(ε+η) := by
    rw [hexact, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hadd _ _ _).trans (add_le_add ?_ (hnode i hi))) (abs_nonneg _)
    rw [abs_sub_comm]
    exact happroxNodes i hi
  exact ((hadd _ _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem signed_cubature_error {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f P : α → ℝ} (hf : Integrable f μ) (hP : Integrable P μ)
    (I : Finset ι) (node : ι → α) (weight estimate : ι → ℝ) {ε η : ℝ}
    (happrox : ∀ x, |f x-P x| ≤ ε)
    (hexact : ∫ x, P x ∂μ = ∑ i ∈ I, weight i*P (node i))
    (hnode : ∀ i ∈ I, |f (node i)-estimate i| ≤ η) :
    |(∫ x, f x ∂μ) - ∑ i ∈ I, weight i*estimate i| ≤
      (1+∑ i ∈ I, |weight i|)*ε+(∑ i ∈ I, |weight i|)*η :=
  signed_cubature_error_ae μ hf hP I node weight estimate (Filter.Eventually.of_forall happrox)
    (fun i _ ↦ happrox (node i)) hexact hnode

theorem floor_node_error {scale : ℝ} (hscale : 0 < scale) (x : ℝ) :
    |x-((⌊scale*x⌋:ℤ):ℝ)/scale| ≤ scale⁻¹ := by
  have hlo := Int.floor_le (scale*x)
  have hhi := Int.lt_floor_add_one (scale*x)
  rw [abs_of_nonneg (by rw [sub_nonneg,div_le_iff₀ hscale]; linarith)]
  calc
    _ = (scale*x-((⌊scale*x⌋:ℤ):ℝ))/scale := by field_simp [hscale.ne']
    _ ≤ 1/scale := div_le_div_of_nonneg_right (by linarith) hscale.le
    _ = _ := one_div _

theorem cubature_outward_grid {mass estimate error vol scale : ℝ} (hmass : 0 ≤ mass) (hv : 0 ≤ vol)
    (hs : 0 < scale) (herr : |mass-estimate| ≤ error) :
    ((max 0 ⌊(estimate-error)*vol*scale⌋:ℤ):ℝ)/scale ≤ mass*vol ∧
    mass*vol ≤ ((⌈(estimate+error)*vol*scale⌉:ℤ):ℝ)/scale := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp herr
  have hl := mul_le_mul_of_nonneg_right (show estimate-error ≤ mass by linarith) hv
  have hh := mul_le_mul_of_nonneg_right (show mass ≤ estimate+error by linarith) hv
  refine ⟨(div_le_iff₀ hs).mpr ?_, (le_div_iff₀ hs).mpr ?_⟩
  · rw [Int.cast_max,Int.cast_zero]
    exact max_le (by positivity) ((Int.floor_le _).trans (mul_le_mul_of_nonneg_right hl hs.le))
  · exact (mul_le_mul_of_nonneg_right hh hs.le).trans (Int.le_ceil _)

#print axioms inverse_midpoint_geometric_error
#print axioms signed_cubature_error_ae
#print axioms signed_cubature_error
#print axioms floor_node_error
#print axioms cubature_outward_grid

end GoldbachT12.T12
