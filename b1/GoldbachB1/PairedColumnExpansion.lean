import GoldbachB1.PairedPrimeBranch
import GoldbachB1.ComparisonWindows

/-! Expand a whole paired score, with all its comparison thresholds,
into the affine rough-prime branches used by the L16 and L22 stopping estimates. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

theorem sum_pairedPrimeBranch_originalWeights {n Z : ℕ} (hn : 1 < n) (hsf : Squarefree n)
    (walls : Finset (Fin 3 × ℝ)) (extra : Finset (BranchLogForm 3))
    (value : Finset (Fin 3 × ℝ) → ℂ) :
    (∑ hits ∈ walls.powerset,
      (pairedPrimeBranch (extra ∪ comparisonRatioWindows walls hits) (value hits)).originalWeight Z n) =
      ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
        let v := pairedPrimeLabels n p u
        (if Z ≤ p ∧ ∀ g ∈ extra, g.Holds n v then value (belowRatioWalls walls n v) else 0) *
          ((Goldbach.srPhi Z u : ℂ) * (Goldbach.srPhi Z ((n / p) / u) : ℂ)) := by
  simp only [pairedPrimeBranch_originalWeight (zero_lt_one.trans hn) hsf]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases h : Z ≤ p
  · simp only [h, true_and, ← sum_mul]
    rw [sum_comparisonRatioWindows hn]
  · simp [h]

#print axioms sum_pairedPrimeBranch_originalWeights

end

end GoldbachT12.B1
