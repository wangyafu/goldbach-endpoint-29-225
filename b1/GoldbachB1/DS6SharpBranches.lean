import GoldbachB1.DS6SingleColumns
import GoldbachB1.DS6PairedColumns
import GoldbachB1.MixedLayerAverage

/-! Use the exact same DS6 sharp weight in the comparison and in the L16 bounds. -/

open Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def pairedColumnBranch (g : Grid) (D : Table) (X : ℕ) (I : ℝ × ℝ)
    (hits : Finset (Fin 3 × ℝ)) : RoughPrimeBranch 3 2 :=
  pairedPrimeBranch (pairedOutputWindows g I ∪ comparisonRatioWindows (pairedRatioWalls g) hits)
    ((Real.log (x X) / D.scale * pairedRatioCoefficient g D hits : ℝ) : ℂ)

theorem sharpWeight_eq_roughBranches (g : Grid) (hg : 0 < g.denominator) (D : Table)
    {t : ℝ} (ht : 1 / 8 < t) {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤ Y X)
    (I : ℕ → ℝ × ℝ) (hIl : 0 < (I X).1) (hIr : 0 < (I X).2) :
    (sharpWeight g D t I X n : ℂ) =
      (∑ k ∈ range 8, ∑ hits ∈ (singleRatioWalls g k).powerset,
        (singleColumnBranch g D X k (I X) hits).originalWeight (sr2Z (Y X) t) n) +
      ∑ hits ∈ (pairedRatioWalls g).powerset,
        (pairedColumnBranch g D X (I X) hits).originalWeight (sr2Z (Y X) t) n := by
  rw [sharp_eq_undeleted, squarefreeSingleColumns_as_roughBranches g hg D ht I hX hIl hIr hn]
  simp only [pairedColumnBranch, squarefreePairedColumns_as_roughBranches g hg D t I X hIl hIr n]
  by_cases h : Squarefree n <;> simp [h, undeleted]

theorem sharpWeight_transform_roughBranches (g : Grid) (hg : 0 < g.denominator) (D : Table)
    {t : ℝ} (ht : 1 / 8 < t) {X : ℕ} (hX : 3 ≤ X)
    (I : ℕ → ℝ × ℝ) (hIl : 0 < (I X).1) (hIr : 0 < (I X).2) (α : Torus) :
    finiteTransform X (fun n ↦ (sharpWeight g D t I X n : ℂ)) α =
      (∑ k ∈ range 8, ∑ hits ∈ (singleRatioWalls g k).powerset, finiteTransform X
        ((singleColumnBranch g D X k (I X) hits).originalWeight (sr2Z (Y X) t)) α) +
      ∑ hits ∈ (pairedRatioWalls g).powerset, finiteTransform X
        ((pairedColumnBranch g D X (I X) hits).originalWeight (sr2Z (Y X) t)) α := by
  let U k hits := (singleColumnBranch g D X k (I X) hits).originalWeight (sr2Z (Y X) t)
  let V hits := (pairedColumnBranch g D X (I X) hits).originalWeight (sr2Z (Y X) t)
  have hsum {ζ : Type} (s : Finset ζ) (w : ζ → ℕ → ℂ) :
      finiteTransform X (fun n ↦ ∑ j ∈ s, w j n) α = ∑ j ∈ s, finiteTransform X (w j) α := by
    simpa only [one_mul] using finiteTransform_sum_mul s X (fun _ ↦ 1) w α
  calc
    _ = finiteTransform X (fun n ↦ (∑ k ∈ range 8, ∑ hits ∈ (singleRatioWalls g k).powerset, U k hits n) +
         ∑ hits ∈ (pairedRatioWalls g).powerset, V hits n) α := by
      unfold finiteTransform
      refine sum_congr rfl fun n hn ↦ congrArg (· * phase (n : ℤ) α) ?_
      have hnY : n ≤ Y X := (mem_Ioc.mp hn).2.trans (by unfold Y; omega)
      exact sharpWeight_eq_roughBranches g hg D ht hX hnY I hIl hIr
    _ = _ := by
      have hadd (w v : ℕ → ℂ) : finiteTransform X (fun n ↦ w n + v n) α =
          finiteTransform X w α + finiteTransform X v α := by
        simp only [finiteTransform, add_mul, sum_add_distrib]
      rw [hadd]
      refine congrArg₂ (· + ·) ?_ (hsum (pairedRatioWalls g).powerset V)
      rw [hsum (range 8) (fun k n ↦ ∑ hits ∈ (singleRatioWalls g k).powerset, U k hits n)]
      exact sum_congr rfl fun k _ ↦ hsum (singleRatioWalls g k).powerset (U k)

#print axioms sharpWeight_eq_roughBranches
#print axioms sharpWeight_transform_roughBranches

end

end GoldbachT12.B1
