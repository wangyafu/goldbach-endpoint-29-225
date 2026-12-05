import GoldbachT12.L15.L2
import GoldbachT12.L16.Decomposition
import GoldbachT12.Endpoint.BranchClosure

/-! A bounded absolute coefficient sum lets sharp-cut estimates pass through the ramp average. -/

open Finset MeasureTheory

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem finiteTransform_sum_mul {ι : Type*} (I : Finset ι) (X : ℕ)
    (c : ι → ℂ) (w : ι → ℕ → ℂ) (α : Torus) :
    finiteTransform X (fun n ↦ ∑ i ∈ I, c i * w i n) α =
      ∑ i ∈ I, c i * finiteTransform X (w i) α := by
  simp only [finiteTransform, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- The norm inside the mixed integral is subadditive in an arbitrary finite
linear combination, so the bound depends on the absolute sum of the weights. -/
theorem mixedIntegral_sum_mul_le {ι : Type*} (I : Finset ι) (U : Set Torus)
    (c : ι → ℂ) (F : Torus → ℂ) (W : ι → Torus → ℂ)
    (hF : MemLp F 2 haar) (hW : ∀ i ∈ I, MemLp (W i) 2 haar) :
    mixedIntegral U F (fun α ↦ ∑ i ∈ I, c i * W i α) ≤
      ∑ i ∈ I, ‖c i‖ * mixedIntegral U F (W i) := by
  have hInt (i : ι) (hi : i ∈ I) : IntegrableOn (fun α ↦ ‖c i‖ * (‖F α‖ * ‖W i α‖)) U haar :=
    ((mixed_integrable hF (hW i hi)).const_mul _).integrableOn
  unfold mixedIntegral
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i hi ↦ hInt i hi)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (integrable_finsetSum _ (fun i hi ↦ hInt i hi)) (Filter.Eventually.of_forall fun α ↦ ?_)
  calc
    _ ≤ ‖F α‖ * ∑ i ∈ I, ‖c i * W i α‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = _ := by
      simp only [norm_mul, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring

theorem mixedIntegral_sum_mul_le_of_uniform {ι : Type*} (I : Finset ι) (U : Set Torus)
    (c : ι → ℂ) (F : Torus → ℂ) (W : ι → Torus → ℂ) {D B : ℝ}
    (hF : MemLp F 2 haar) (hW : ∀ i ∈ I, MemLp (W i) 2 haar)
    (hB : 0 ≤ B) (hD : (∑ i ∈ I, ‖c i‖) ≤ D)
    (h : ∀ i ∈ I, mixedIntegral U F (W i) ≤ B) :
    mixedIntegral U F (fun α ↦ ∑ i ∈ I, c i * W i α) ≤ D * B := by
  calc
    _ ≤ ∑ i ∈ I, ‖c i‖ * mixedIntegral U F (W i) := mixedIntegral_sum_mul_le I U c F W hF hW
    _ ≤ ∑ i ∈ I, ‖c i‖ * B := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)
    _ = (∑ i ∈ I, ‖c i‖) * B := by rw [sum_mul]
    _ ≤ D * B := mul_le_mul_of_nonneg_right hD hB

/-- The Fourier transform commutes with the uniform average over the
`X` rows indexed by `Icc 1 X`. -/
theorem finiteTransform_Icc_average (X : ℕ) (w : ℕ → ℕ → ℝ) (α : Torus) :
    finiteTransform X (fun n ↦ (((∑ j ∈ Icc 1 X, w j n) / (X : ℝ) : ℝ) : ℂ)) α =
      ∑ j ∈ Icc 1 X, (X : ℂ)⁻¹ * finiteTransform X (fun n ↦ (w j n : ℂ)) α := by
  have he (n : ℕ) : (((∑ j ∈ Icc 1 X, w j n) / (X : ℝ) : ℝ) : ℂ) =
      ∑ j ∈ Icc 1 X, (X : ℂ)⁻¹ * (w j n : ℂ) := by
    push_cast
    rw [div_eq_inv_mul, mul_sum]
  simp_rw [he]
  exact finiteTransform_sum_mul _ _ _ _ _

/-- The absolute coefficients of the uniform average sum to one, even
when the number of rows grows with the scale. -/
theorem mixedIntegral_Icc_average_le {X : ℕ} (hX : 0 < X) (U : Set Torus) (F : Torus → ℂ)
    (hF : MemLp F 2 haar) (w : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ Icc 1 X, mixedIntegral U F (finiteTransform X (fun n ↦ (w j n : ℂ))) ≤ B) :
    mixedIntegral U F (finiteTransform X (fun n ↦ (((∑ j ∈ Icc 1 X, w j n) / (X : ℝ) : ℝ) : ℂ))) ≤
      B := by
  rw [funext (finiteTransform_Icc_average X w)]
  have hNorm : (∑ _j ∈ Icc 1 X, ‖(X : ℂ)⁻¹‖) = 1 := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, norm_inv, Complex.norm_natCast]
    simp [show (X : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hX.ne']
  simpa only [one_mul] using mixedIntegral_sum_mul_le_of_uniform (Icc 1 X) U (fun _ ↦ (X : ℂ)⁻¹) F
    (fun j ↦ finiteTransform X (fun n ↦ (w j n : ℂ))) hF
    (fun _ _ ↦ Endpoint.finiteTransform_memLp ..) hB hNorm.le h

#print axioms finiteTransform_sum_mul
#print axioms mixedIntegral_sum_mul_le_of_uniform
#print axioms finiteTransform_Icc_average
#print axioms mixedIntegral_Icc_average_le

end

end GoldbachT12.B1
