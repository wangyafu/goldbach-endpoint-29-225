import GoldbachB1.DS6SharpBranches
import GoldbachB1.DS6PairedFreezing
import GoldbachB1.StepVarianceTransfer
import GoldbachT12.Endpoint.LocalEndpoint

/-! The finite family of rough-prime branches for an actual DS6 sharp cut. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L15 L16 L22

noncomputable section

abbrev SingleColumnIndex := Σ k : ℕ, Finset (Finset (Fin (k + 1)) × ℝ)
abbrev PairedColumnIndex := Finset (Fin 3 × ℝ)
abbrev SharpColumnIndex := SingleColumnIndex ⊕ PairedColumnIndex

theorem sr2Z_Y_eq_roughCutoff (X : ℕ) (t : ℝ) : sr2Z (Y X) t = Endpoint.roughCutoff X t := by
  simp only [sr2Z, Y, x, Endpoint.roughCutoff, Nat.cast_mul, Nat.cast_ofNat]

def sharpSingleIndices (g : Grid) : Finset SingleColumnIndex :=
  (range 8).sigma fun k ↦ (singleRatioWalls g k).powerset

def sharpColumnIndices (g : Grid) : Finset SharpColumnIndex :=
  (sharpSingleIndices g).disjSum (pairedRatioWalls g).powerset

def sharpColumnDegree : SharpColumnIndex → ℕ
  | .inl i => i.1 + 1
  | .inr _ => 3

def sharpColumnRough : SharpColumnIndex → ℕ
  | .inl _ => 1
  | .inr _ => 2

def sharpColumnBranch (g : Grid) (D : Table) (X : ℕ) (I : ℝ × ℝ) :
    (i : SharpColumnIndex) → RoughPrimeBranch (sharpColumnDegree i) (sharpColumnRough i)
  | .inl i => singleColumnBranch g D X i.1 I i.2
  | .inr i => pairedColumnBranch g D X I i

theorem sharpColumn_shape (g : Grid) {i : SharpColumnIndex} (hi : i ∈ sharpColumnIndices g) :
    sharpColumnDegree i ≤ 8 ∧ 0 < sharpColumnRough i ∧ sharpColumnRough i ≤ 2 := by
  cases i with
  | inl i =>
    have hj : i ∈ sharpSingleIndices g := inl_mem_disjSum.mp hi
    have hk := mem_range.mp (mem_sigma.mp hj).1
    simp only [sharpColumnDegree, sharpColumnRough]
    omega
  | inr i =>
    change 3 ≤ 8 ∧ 0 < 2 ∧ 2 ≤ 2
    decide

theorem sharpColumnBranch_scale_le (g : Grid) (D : Table) (hD : D.Valid) {X : ℕ} (hX : 1 ≤ X)
    (I : ℝ × ℝ) (i : SharpColumnIndex) :
    ‖(sharpColumnBranch g D X I i).scale‖ ≤ (2 * coefficientBudget D) * logScale X := by
  cases i with
  | inl i =>
    exact (singleColumnBranch_scale_le g D hD hX i.1 I i.2).trans
      (mul_le_mul_of_nonneg_right (by linarith [coefficientBudget_pos D]) (zero_le_one.trans (logScale_one_le hX)))
  | inr i => exact pairedRatioBranch_scale_le g D hD hX i _

theorem sharpWeight_transform_columns (g : Grid) (hg : 0 < g.denominator) (D : Table)
    {t : ℝ} (ht : 1 / 8 < t) {X : ℕ} (hX : 3 ≤ X) (I : ℝ × ℝ) (hIl : 0 < I.1) (hIr : 0 < I.2) (α : Torus) :
    finiteTransform X (fun n ↦ (sharpWeight g D t (fun _ ↦ I) X n : ℂ)) α =
      ∑ i ∈ sharpColumnIndices g,
        finiteTransform X ((sharpColumnBranch g D X I i).originalWeight (sr2Z (Y X) t)) α := by
  rw [sharpColumnIndices, sum_disjSum, sharpSingleIndices, sum_sigma]
  exact sharpWeight_transform_roughBranches g hg D ht hX (fun _ ↦ I) hIl hIr α

theorem sharpColumn_free_decomposition (g : Grid) (hg : 0 < g.denominator) (D : Table)
    (X Z : ℕ) (I : ℝ × ℝ) (hIl : 0 < I.1) (hIr : 0 < I.2) (z H : ℝ) (α : Torus) :
    (∑ i ∈ sharpColumnIndices g, finiteTransform X (productFreePart (sharpColumnBranch g D X I i) z H Z) α) =
      (∑ i ∈ sharpSingleIndices g, finiteTransform X (productFreePart (singleColumnBranch g D X i.1 I i.2) z H Z) α) +
      finiteTransform X (fun n ↦ pairedFreeWeightAt g D I X Z z H n n) α := by
  rw [sharpColumnIndices, sum_disjSum]
  refine congrArg₂ (· + ·) rfl ?_
  let s := (pairedRatioWalls g).powerset
  let w hits := productFreePart (pairedColumnBranch g D X I hits) z H Z
  change (∑ hits ∈ s, finiteTransform X (w hits) α) = _
  calc
    _ = finiteTransform X (fun n ↦ ∑ hits ∈ s, w hits n) α := by
      symm
      simpa only [one_mul] using finiteTransform_sum_mul s X (fun _ ↦ 1) w α
    _ = _ := by
      unfold finiteTransform
      refine sum_congr rfl fun n hn ↦ congrArg (fun c ↦ c * phase (n : ℤ) α) ?_
      exact ds6Paired_productFreePart_eq g hg D I hIl hIr (mem_Ioc.mp hn).1 X Z z H

theorem eventually_sharpWeight_total_square (g : Grid) (D : Table) (hD : D.Valid) {t : ℝ} (ht : 1 / 8 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ I : ℝ × ℝ,
      squareIntegral Set.univ (finiteTransform X (fun n ↦ (sharpWeight g D t (fun _ ↦ I) X n : ℂ))) ≤
        K * X * logScale X ^ 2 := by
  let cap (X : ℕ) : ℝ × ℝ := (1, Y X)
  obtain ⟨K, hK, N, _, hN⟩ := sharpWeight_norm g D hD ht cap
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop N] with X hX
  intro I
  let U n := (sharpWeight g D t (fun _ ↦ I) X n : ℂ)
  let V n := (sharpWeight g D t cap X n : ℂ)
  have hle (n : ℕ) (hn : n ∈ Ioc 0 X) : ‖U n‖ ≤ ‖V n‖ := by
    by_cases h : outputTest I n ∧ Squarefree n
    · have hnY : n ≤ Y X := (mem_Ioc.mp hn).2.trans (by unfold Y; omega)
      have htest : outputTest (cap X) n := ⟨h.1.1, h.1.1, Nat.cast_le.mpr hnY⟩
      simp only [U, V, sharpWeight, if_pos h, if_pos (And.intro htest h.2)]
      exact le_rfl
    · simp [U, sharpWeight, h]
  have hgrid : gridMean (P X) (grid (P X)) (expSum V (Y X)) ≤ K * X * logScale X ^ 2 := hN X hX
  exact (squareIntegral_finiteTransform_le_gridMean (X := X) (by unfold Y; omega) U V hle).trans hgrid

#print axioms sharpWeight_transform_columns
#print axioms sharpColumn_free_decomposition
#print axioms eventually_sharpWeight_total_square

end

end GoldbachT12.B1
