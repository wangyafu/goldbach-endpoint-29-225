import GoldbachB1.DS6CompactGap
import GoldbachB1.MixedLayerAverage

/-! The actual compact branch is an average of sharp cuts with total weight one. -/

open Finset MeasureTheory Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16

noncomputable section

open private guardSlot from Goldbach.DoubleSieve6GapGuard
open private slotEndpoints from Goldbach.DoubleSieve6PiecesRamps

theorem rampSlice_quarter_support (s : Slot) {X j : ℕ} (hj : j ∈ Icc 1 X) :
    x X / 4 ≤ (Pieces.rampSlice s X j).1 ∧ (Pieces.rampSlice s X j).1 ≤ (Pieces.rampSlice s X j).2 ∧
      (Pieces.rampSlice s X j).2 ≤ 2 * x X := by
  refine ⟨?_, (Pieces.rampSlice_support s hj).2⟩
  have hj₁ := (mem_Icc.mp hj).1
  cases s <;> simp only [Pieces.rampSlice, slotEndpoints, x]
  · have hl : 250 * X ≤ 250 * X + j - 1 := by omega
    have h : ((250 * X : ℕ) : ℝ) ≤ ((250 * X + j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hl
    push_cast at h
    linarith
  · have hl : 500 * X ≤ 500 * X + j - 1 := by omega
    have h : ((500 * X : ℕ) : ℝ) ≤ ((500 * X + j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hl
    push_cast at h
    linarith [Nat.cast_nonneg (α := ℝ) X]

/-- The very same decomposed weights used in the physical gap have exact
sharp-cut averages on the refined grids. -/
theorem compact225_decomposed_eq_rampWeight {μ : ℝ} (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ)
    (ρ : Goldbach.DS6.Finite.compact225.GuardedIndex → DSWeight) (i : Goldbach.DS6.Finite.compact225.GuardedIndex) :
    let w := Goldbach.DS6.Finite.compact225
    let b := W.branches ρ i
    ∃ M : ℕ, 0 < M ∧ (compactClippedGrid M).Valid w.exponent ∧ ∃ D : Table, D.Valid ∧
      b.decomposed = Pieces.rampWeight (compactClippedGrid M) D (w.exponent : ℝ) b.slot := by
  let w := Goldbach.DS6.Finite.compact225
  cases i with
  | inl j =>
    let s := (Goldbach.DS6.Finite.compact225.termAt j).slot
    obtain ⟨M, hM, _, hg, hTable⟩ := compact225_clipped_tables W s
    refine ⟨M, hM, hg, clippedTable (W.table j), (hTable j).1, ?_⟩
    change rampedWeight s (sharpScore s (w.exponent : ℝ) (W.decomposedScore j)) =
      Pieces.rampWeight (compactClippedGrid M) (clippedTable (W.table j)) (w.exponent : ℝ) s
    have he : W.decomposedScore j = (clippedTable (W.table j)).score (compactClippedGrid M) := by
      funext u
      have h := ((hTable j).2 u).symm
      cases hs : (Goldbach.DS6.Finite.compact225.termAt j).slot <;>
        simpa only [s, hs, Witness.gridIn, ClippedWitness.decomposedScore] using h
    rw [he, sharpScore_eq_table, ramped_sharpWeight_eq_rampWeight]
  | inr j =>
    let s := guardSlot j
    obtain ⟨M, hM, _, hg, _⟩ := compact225_clipped_tables W s
    refine ⟨M, hM, hg, roughTable, roughTable_valid, ?_⟩
    change rampedWeight s (sharpScore s (w.exponent : ℝ) (fun _ ↦ 1)) =
      Pieces.rampWeight (compactClippedGrid M) roughTable (w.exponent : ℝ) s
    rw [← roughTable_score (compactClippedGrid M), sharpScore_eq_table, ramped_sharpWeight_eq_rampWeight]

/-- Fourier transformation commutes with the exact `1/X`-weighted average of
all sharp cuts of a trapezoid. -/
theorem rampWeight_transform_layers (g : Grid) (D : Table) (t : ℝ) (s : Slot)
    {X : ℕ} (hX : 0 < X) (α : Torus) :
    finiteTransform X (fun n ↦ (Pieces.rampWeight g D t s X n : ℂ)) α =
      ∑ j ∈ Icc 1 X, (X : ℂ)⁻¹ * finiteTransform X
        (fun n ↦ (Pieces.sharpWeight g D t (fun _ ↦ Pieces.rampSlice s X j) X n : ℂ)) α := by
  simpa only [Pieces.rampWeight_layers g D t s hX] using
    finiteTransform_Icc_average X (fun j n ↦ Pieces.sharpWeight g D t (fun _ ↦ Pieces.rampSlice s X j) X n) α

/-- Apply a uniform mixed bound to the ramp weight itself with no factor
depending on the number of layers. -/
theorem mixedIntegral_rampWeight_le (g : Grid) (D : Table) (t : ℝ) (s : Slot)
    {X : ℕ} (hX : 0 < X) (U : Set Torus) (F : Torus → ℂ) (hF : MemLp F 2 haar)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ Icc 1 X, mixedIntegral U F (finiteTransform X
      (fun n ↦ (Pieces.sharpWeight g D t (fun _ ↦ Pieces.rampSlice s X j) X n : ℂ))) ≤ B) :
    mixedIntegral U F (finiteTransform X (fun n ↦ (Pieces.rampWeight g D t s X n : ℂ))) ≤ B := by
  simpa only [Pieces.rampWeight_layers g D t s hX] using
    mixedIntegral_Icc_average_le hX U F hF
      (fun j n ↦ Pieces.sharpWeight g D t (fun _ ↦ Pieces.rampSlice s X j) X n) hB h

#print axioms compact225_decomposed_eq_rampWeight
#print axioms rampSlice_quarter_support
#print axioms rampWeight_transform_layers
#print axioms mixedIntegral_rampWeight_le

end

end GoldbachT12.B1
