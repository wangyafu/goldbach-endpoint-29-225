import GoldbachT12.L15.L2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sum uniform square-integral estimates with signed complex coefficients. -/

open Finset MeasureTheory

namespace GoldbachT12.B1

open L15

theorem squareIntegral_sum_mul_le {ι : Type*} (I : Finset ι) (U : Set Torus)
    (c : ι → ℂ) (F : ι → Torus → ℂ) (hF : ∀ i ∈ I, MemLp (F i) 2 haar)
    {B : ℝ} (hB : ∀ i ∈ I, squareIntegral U (F i) ≤ B) :
    squareIntegral U (fun α ↦ ∑ i ∈ I, c i * F i α) ≤ (∑ i ∈ I, ‖c i‖) ^ 2 * B := by
  let W := ∑ i ∈ I, ‖c i‖
  have hw : 0 ≤ W := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hInt (i : ι) (hi : i ∈ I) : IntegrableOn (fun α ↦ ‖c i‖ * ‖F i α‖ ^ 2) U haar :=
    ((hF i hi).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _ |>.integrableOn
  have hpoint (α : Torus) : ‖∑ i ∈ I, c i * F i α‖ ^ 2 ≤ W * ∑ i ∈ I, ‖c i‖ * ‖F i α‖ ^ 2 := by
    have hnorm : ‖∑ i ∈ I, c i * F i α‖ ≤ ∑ i ∈ I, ‖c i‖ * ‖F i α‖ := by
      simpa only [norm_mul] using norm_sum_le I (fun i ↦ c i * F i α)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun i _ ↦ norm_nonneg (c i))
      (fun i _ ↦ mul_nonneg (norm_nonneg (c i)) (sq_nonneg (‖F i α‖)))
    intro i _
    exact le_of_eq (by ring)
  calc
    _ ≤ ∫ α in U, W * ∑ i ∈ I, ‖c i‖ * ‖F i α‖ ^ 2 ∂haar :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((integrable_finsetSum _ hInt).const_mul W) (Filter.Eventually.of_forall hpoint)
    _ = W * ∑ i ∈ I, ‖c i‖ * squareIntegral U (F i) := by
      rw [integral_const_mul, integral_finsetSum _ hInt]
      simp_rw [integral_const_mul, squareIntegral]
    _ ≤ W * ∑ i ∈ I, ‖c i‖ * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hB i hi) (norm_nonneg _)) hw
    _ = _ := by rw [← sum_mul]; dsimp only [W]; ring

#print axioms squareIntegral_sum_mul_le

end GoldbachT12.B1
