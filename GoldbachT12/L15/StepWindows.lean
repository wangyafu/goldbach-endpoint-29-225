import GoldbachT12.L15.Fourier
import Mathlib.Data.Nat.Log

/-! Integrating the whole Dirichlet kernel against a step-window bound. -/

open scoped BigOperators
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def stepWindow (d : ℕ) (w : ℝ) : Set Torus := {α | ‖d • α‖ ≤ w}

theorem measurableSet_stepWindow (d : ℕ) (w : ℝ) : MeasurableSet (stepWindow d w) :=
  (isClosed_le (continuous_nsmul d).norm continuous_const).measurableSet

theorem continuous_dirichletBlock (N : ℕ) : Continuous (dirichletBlock N) := by
  unfold dirichletBlock
  exact continuous_finsetSum _ fun j _ ↦ continuous_phase _

private def width (N : ℕ) (w₀ : ℝ) (j : ℕ) : ℝ := max w₀ (min (1 / 2) ((2 : ℝ)^j / N))

private theorem norm_torus_le_half (α : Torus) : ‖α‖ ≤ 1 / 2 := by
  simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := α) one_ne_zero

private theorem one_band {N : ℕ} (hN : 0 < N) (w₀ : ℝ) (α : Torus) :
    ∃ j < Nat.clog 2 N + 1, ‖α‖ ≤ width N w₀ j ∧ ‖dirichletBlock N α‖ ≤ (N : ℝ) / (2 : ℝ)^j := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hex : ∃ j : ℕ, ‖α‖ ≤ (2 : ℝ) ^ j / N :=
    ⟨Nat.clog 2 N, (norm_torus_le_half α).trans (by
      exact (show (1 : ℝ) / 2 ≤ 1 by norm_num).trans ((one_le_div hN').mpr hp))⟩
  let j := Nat.find hex
  have hj : ‖α‖ ≤ (2 : ℝ) ^ j / N := Nat.find_spec hex
  have hj' : j ≤ Nat.clog 2 N := Nat.find_min' hex (by
    exact (norm_torus_le_half α).trans (by linarith [(one_le_div hN').mpr hp]))
  refine ⟨j, Nat.lt_succ_of_le hj', (le_min (norm_torus_le_half α) hj).trans (le_max_right _ _), ?_⟩
  by_cases hj0 : j = 0
  · rw [hj0]
    simpa using norm_dirichletBlock_le N α
  · obtain ⟨k, hkJ⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hk : (2 : ℝ)^k / N < ‖α‖ := lt_of_not_ge
      (Nat.find_min hex (show k < j by omega))
    rw [hkJ]
    have hD := norm_dirichletBlock_mul_norm_le N α
    have ht : ‖dirichletBlock N α‖ * ((2 : ℝ)^k / N) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _)).trans hD
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^(k+1))).mpr
    rw [pow_succ]
    rw [← mul_div_assoc, div_le_iff₀ hN'] at ht
    nlinarith only [ht]

/-- A dyadic window estimate for the whole geometric sum, including its central window. -/
theorem integrate_dirichlet_step {μ : Measure Torus} {U : Set Torus} (hU : MeasurableSet U)
    {φ ψ : Torus → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ α, 0 ≤ ψ α) (hdom : ∀ α ∈ U, φ α ≤ ψ α)
    {N : ℕ} (hN : 0 < N) (d : ℕ) {w₀ B ξ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1 / 2)
    (hB : 0 ≤ B) (hξ : 0 ≤ ξ)
    (hstep : ∀ w, w₀ ≤ w → w ≤ 1 / 2 → ∫ α in stepWindow d w, ψ α ∂μ ≤ B * (w + ξ)) :
    ∫ α in U, φ α * ‖dirichletBlock N (d • α)‖ ∂μ ≤
      B * ((Nat.clog 2 N : ℝ) + 1 + 2 * N * (w₀ + ξ)) := by
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let I := Finset.range (Nat.clog 2 N + 1)
  let c (j : ℕ) : ℝ := (N : ℝ) / (2 : ℝ)^j
  let W (j : ℕ) := stepWindow d (width N w₀ j)
  let g (j : ℕ) (α : Torus) := c j * (W j).indicator ψ α
  have hW (j : ℕ) : MeasurableSet (W j) := measurableSet_stepWindow _ _
  have hc (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  have hg (j : ℕ) : Integrable (g j) μ := (hψ.indicator (hW j)).const_mul _
  have hg₀ (j : ℕ) (α : Torus) : 0 ≤ g j α := by
    apply mul_nonneg (hc j)
    by_cases h : α ∈ W j
    · simpa only [Set.indicator_of_mem h] using hψ₀ α
    · simp [Set.indicator_of_notMem h]
  have hcont : Continuous (fun α : Torus ↦ ‖dirichletBlock N (d • α)‖) :=
    ((continuous_dirichletBlock N).comp (continuous_nsmul d)).norm
  have hint : Integrable (fun α ↦ φ α * ‖dirichletBlock N (d • α)‖) μ :=
    hφ.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_dirichletBlock_le N _)
  have hpoint (α : Torus) (hα : α ∈ U) : φ α * ‖dirichletBlock N (d • α)‖ ≤ ∑ j ∈ I, g j α := by
    obtain ⟨j, hj, hw, hk⟩ := one_band hN w₀ (d • α)
    have hjW : α ∈ W j := hw
    have hp := mul_le_mul (hdom α hα) hk (norm_nonneg _) (hψ₀ α)
    have hh : ψ α * c j = g j α := by
      change ψ α * c j = c j * (W j).indicator ψ α
      rw [Set.indicator_of_mem hjW, mul_comm]
    exact (hp.trans_eq hh).trans (Finset.single_le_sum (fun k _ ↦ hg₀ k α) (Finset.mem_range.mpr hj))
  have hbound (j : ℕ) : ∫ α in U, g j α ∂μ ≤ B * (1 + (N * (w₀ + ξ)) * (1 / 2 : ℝ)^j) := by
    have hwidth : width N w₀ j ≤ 1 / 2 := max_le hw₁ (min_le_left _ _)
    have hwidth' : width N w₀ j ≤ w₀ + (2 : ℝ)^j / N :=
      max_le (le_add_of_nonneg_right (by positivity))
        ((min_le_right _ _).trans (le_add_of_nonneg_left hw₀))
    simp only [g]
    rw [integral_const_mul, integral_indicator (hW j), Measure.restrict_restrict (hW j)]
    calc
      _ ≤ c j * ∫ α in W j, ψ α ∂μ := by
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hψ.integrableOn (Filter.Eventually.of_forall hψ₀)
            (Set.inter_subset_left : W j ∩ U ⊆ W j).eventuallyLE) (hc j)
      _ ≤ c j * (B * (width N w₀ j + ξ)) :=
        mul_le_mul_of_nonneg_left (hstep _ (le_max_left _ _) hwidth) (hc j)
      _ ≤ c j * (B * (w₀ + (2 : ℝ)^j / N + ξ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hwidth' _) hB) (hc j)
      _ = _ := by
        dsimp [c]
        rw [div_pow, one_pow]
        field_simp
        ring
  calc
    _ ≤ ∫ α in U, (∑ j ∈ I, g j α) ∂μ := setIntegral_mono_on hint.integrableOn
      (integrable_finsetSum _ fun j _ ↦ (hg j).integrableOn) hU hpoint
    _ = ∑ j ∈ I, ∫ α in U, g j α ∂μ := integral_finsetSum _ (fun j _ ↦ (hg j).integrableOn)
    _ ≤ ∑ j ∈ I, B * (1 + (N * (w₀ + ξ)) * (1 / 2 : ℝ)^j) := Finset.sum_le_sum fun j _ ↦ hbound j
    _ ≤ _ := by
      have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) (Nat.clog 2 N + 1)
      have hh : (∑ j ∈ I, (1 / 2 : ℝ)^j) ≤ 2 := by
        dsimp [I]
        nlinarith only [hgeom, show 0 ≤ (1 / 2 : ℝ)^(Nat.clog 2 N + 1) by positivity]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ hB
      calc
        _ ≤ (Nat.clog 2 N : ℝ) + 1 + (N * (w₀ + ξ)) * 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity)) _
        _ = _ := by ring

#print axioms integrate_dirichlet_step

end
end L15
end GoldbachT12
