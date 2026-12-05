import GoldbachT12.Core
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz in a form convenient for the mixed integral in L15. -/

open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def squareIntegral (U : Set Torus) (F : Torus → ℂ) : ℝ :=
  ∫ α in U, ‖F α‖^2 ∂haar

def mixedIntegral (U : Set Torus) (F W : Torus → ℂ) : ℝ :=
  ∫ α in U, ‖F α‖ * ‖W α‖ ∂haar

theorem squareIntegral_nonneg (U : Set Torus) (F : Torus → ℂ) : 0 ≤ squareIntegral U F :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

theorem squareIntegral_mono {U V : Set Torus} {F : Torus → ℂ} (hF : MemLp F 2 haar)
    (hUV : U ⊆ V) : squareIntegral U F ≤ squareIntegral V F :=
  setIntegral_mono_set (hF.integrable_norm_pow (by decide)).integrableOn
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)) hUV.eventuallyLE

theorem mixed_integrable {F W : Torus → ℂ} (hF : MemLp F 2 haar) (hW : MemLp W 2 haar) :
    Integrable (fun α ↦ ‖F α‖ * ‖W α‖) haar := by
  have hs := (hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
    (hW.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  apply hs.mono' (hF.1.norm.mul hW.1.norm)
  refine Filter.Eventually.of_forall fun α ↦ ?_
  change ‖‖F α‖ * ‖W α‖‖ ≤ ‖F α‖^2 + ‖W α‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith only [sq_nonneg (‖F α‖ - ‖W α‖), sq_nonneg (‖F α‖), sq_nonneg (‖W α‖)]

theorem mixed_cauchy_le {U : Set Torus} {F W : Torus → ℂ} (hF : MemLp F 2 haar)
    (hW : MemLp W 2 haar) {B : ℝ} (hB : 0 ≤ B)
    (hprod : squareIntegral U F * squareIntegral U W ≤ B^2) : mixedIntegral U F W ≤ B := by
  have hc : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hi (f : Torus → ℂ) (hf : MemLp f 2 haar) : MemLp f (ENNReal.ofReal (2 : ℝ)) (haar.restrict U) := by
    simpa using hf.restrict U
  have h := integral_mul_norm_le_Lp_mul_Lq hc (hi F hF) (hi W hW)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans ?_
  apply le_of_sq_le_sq _ hB
  change (Real.sqrt (squareIntegral U F) * Real.sqrt (squareIntegral U W))^2 ≤ B^2
  rw [mul_pow, Real.sq_sqrt (squareIntegral_nonneg U F), Real.sq_sqrt (squareIntegral_nonneg U W)]
  exact hprod

#print axioms mixed_cauchy_le

end
end L15
end GoldbachT12
