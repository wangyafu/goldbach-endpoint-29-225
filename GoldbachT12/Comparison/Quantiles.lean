import GoldbachT12.Comparison.TerminalCharge
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The terminal price equals the inner product of the same-order layer quantiles. -/

open scoped BigOperators
open MeasureTheory

namespace GoldbachT12.T12

noncomputable section

def initialInterval (A : ℝ) : ℝ → ℝ := (Set.Ico 0 A).indicator (fun _ ↦ 1)

private theorem interval_overlap (a b : ℝ) :
    (fun u ↦ initialInterval a u * initialInterval b u) = initialInterval (min a b) := by
  funext u
  classical
  by_cases h0 : 0 ≤ u <;> by_cases ha : u < a <;> by_cases hb : u < b <;>
    simp [initialInterval, Set.mem_Ico, h0, ha, hb]

private theorem initialInterval_integrable (a : ℝ) : Integrable (initialInterval a) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact integrableOn_const (by simp [Real.volume_Ico])

private theorem integral_initialInterval {a : ℝ} (ha : 0 ≤ a) : ∫ u, initialInterval a u = a := by
  rw [initialInterval, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico_of_le ha]
  simp

def sameOrderQuantile (a : ℕ → ℝ) (H : ℕ) (Q : ℝ) (u : ℝ) : ℝ :=
  Q⁻¹ * ∑ s ∈ Finset.range H, initialInterval (a s) u

theorem integral_sameOrderQuantile_mul (a b : ℕ → ℝ) (H J : ℕ) (Q : ℝ)
    (ha : ∀ s < H, 0 ≤ a s) (hb : ∀ v < J, 0 ≤ b v) :
    (∫ u, sameOrderQuantile a H Q u * sameOrderQuantile b J Q u) =
      (Q^2)⁻¹ * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J, min (a s) (b v) := by
  have hp (u : ℝ) : sameOrderQuantile a H Q u * sameOrderQuantile b J Q u =
      (Q^2)⁻¹ * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J, initialInterval (min (a s) (b v)) u := by
    simp only [sameOrderQuantile, ← congrFun (interval_overlap (a _) (b _)), ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  simp_rw [hp, integral_const_mul]
  rw [integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ fun v _ ↦ initialInterval_integrable _)]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_finsetSum _ (fun v _ ↦ initialInterval_integrable _)]
  exact Finset.sum_congr rfl fun v hv ↦ integral_initialInterval
    (le_min (ha s (Finset.mem_range.mp hs)) (hb v (Finset.mem_range.mp hv)))

theorem terminalCharge_mean_le_quantile {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (r l : α → ℕ) (a b : ℕ → ℝ) {T : ℝ}
    (hT : totalMass w ≤ T) (H J : ℕ) (Q : ℝ)
    (ha : ∀ s < H, layerMass w r s ≤ a s) (hb : ∀ v < J, layerMass w l v ≤ b v) :
    pairMean w (terminalCharge r l a b H J Q) ≤
      T * ∫ u, sameOrderQuantile a H Q u * sameOrderQuantile b J Q u := by
  have hm (v : α → ℕ) (i : ℕ) : 0 ≤ layerMass w v i := Finset.sum_nonneg fun x _ ↦ by
    apply mul_nonneg (hw x)
    unfold layerIndicator
    split <;> norm_num
  rw [integral_sameOrderQuantile_mul a b H J Q (fun s hs ↦ (hm r s).trans (ha s hs))
    (fun v hv ↦ (hm l v).trans (hb v hv))]
  simpa only [mul_left_comm T] using terminalCharge_mean_le w hw r l a b hT H J Q ha hb

#print axioms integral_sameOrderQuantile_mul
#print axioms terminalCharge_mean_le_quantile

end
end GoldbachT12.T12
