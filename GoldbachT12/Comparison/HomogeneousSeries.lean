import GoldbachT12.Comparison.HomogeneousRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The product of geometric series regrouped by total degree. -/

open scoped BigOperators
open Finset.Nat

namespace GoldbachT12.T12

private theorem norm_powerMonomial {k : ℕ} (u : Fin k → ℝ) (e : Fin k → ℕ) :
    ‖powerMonomial u e‖ = powerMonomial (fun i ↦ |u i|) e := by
  simp only [powerMonomial,norm_prod,norm_pow,Real.norm_eq_abs]

private theorem hasSum_powerMonomial (k : ℕ) (u : Fin k → ℝ) (hu : ∀ i, |u i| < 1) :
    HasSum (powerMonomial u) (∏ i, (1-u i)⁻¹) := by
  induction k with
  | zero =>
    have : Subsingleton (Fin 0 → ℕ) := ⟨fun _ _ ↦ funext (fun i ↦ Fin.elim0 i)⟩
    let : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton Fin.elim0
    have he : powerMonomial u = fun _ ↦ (1:ℝ) := by funext e; simp [powerMonomial]
    rw [he,Finset.univ_eq_empty,Finset.prod_empty]
    simp
  | succ k ih =>
    let tail (i : Fin k) := u i.succ
    have hf := hasSum_geometric_of_norm_lt_one (show ‖u 0‖ < 1 by simpa only [Real.norm_eq_abs] using hu 0)
    have hg := ih tail (fun i ↦ hu i.succ)
    have hf' : Summable (fun n : ℕ ↦ ‖(u 0)^n‖) := by
      simp only [norm_pow]
      exact (hasSum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs,abs_abs] using hu 0)).summable
    have hg' : Summable (fun e ↦ ‖powerMonomial tail e‖) := by
      simp only [norm_powerMonomial]
      exact (ih (fun i ↦ |tail i|) (fun i ↦ by simpa only [abs_abs] using hu i.succ)).summable
    let f := Fin.consEquiv (fun _ : Fin (k+1) ↦ ℕ)
    apply f.hasSum_iff.mp
    have h := hf.mul hg (summable_mul_of_summable_norm hf' hg')
    rw [Fin.prod_univ_succ]
    have he : powerMonomial u ∘ f = fun e ↦ u 0 ^ e.1 * powerMonomial tail e.2 := by
      funext e
      simp only [f,Function.comp_apply,Fin.consEquiv_apply,powerMonomial,Fin.prod_univ_succ,
        Fin.cons_zero,Fin.cons_succ,tail]
    rw [he]
    exact h

theorem hasSum_completeHomogeneous {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, |u i| < 1) :
    HasSum (completeHomogeneous u) (∏ i, (1-u i)⁻¹) := by
  let e := sigmaAntidiagonalTupleEquivTuple k
  have h := e.hasSum_iff.mpr (hasSum_powerMonomial k u hu)
  apply h.sigma
  intro n
  unfold completeHomogeneous
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype (fun v : antidiagonalTuple k n ↦ powerMonomial u v)

theorem abs_completeHomogeneous_le {k : ℕ} {u ρ : Fin k → ℝ} (h : ∀ i, |u i| ≤ ρ i) (n : ℕ) :
    |completeHomogeneous u n| ≤ completeHomogeneous ρ n := by
  unfold completeHomogeneous
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [← Real.norm_eq_abs,norm_powerMonomial]
  exact Finset.prod_le_prod (fun i _ ↦ pow_nonneg (abs_nonneg _) _) (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (h i) _)

#print axioms hasSum_completeHomogeneous
#print axioms abs_completeHomogeneous_le

end GoldbachT12.T12
