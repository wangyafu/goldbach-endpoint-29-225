import GoldbachB1.DS6SharpFamily
import GoldbachB1.DS6SingleSpectrum
import GoldbachB1.DS6PairedSpectrum
import GoldbachB1.SharpSpectrumAssembly

/-! The free part of a sharp DS6 weight includes all one- and two-cofactor
columns. The bound is uniform over the output interval. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16 L22

theorem eventually_ds6_sharp_freeSpectrum (GRH : DirichletLZerosOnLine)
    (g : Grid) (hg : 0 < g.denominator) (D : Table) (hD : D.Valid)
    {a t' t σ r s θ ρ ρ' C ξ B u q : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 400) (ha : 2000 * r ≤ a) (ha' : a < 1 / 6)
    (hσ : 2000 * r ≤ σ) (hρ' : 2 * r ≤ ρ') (hs : 0 ≤ s) (hsr : 2 * s < r / 4)
    (hat : a + 2 * s < t') (htt : t' + 2 * θ < t) (hθ : θ ≤ 1 / 2)
    (ht : 0 < t) (hρ : 0 < ρ) (hρ₁ : ρ < 1 / 2) (hheight : θ + ρ' < ρ) (hC : 1 ≤ C)
    (hξ : 0 < ξ) (hv : 0 ≤ 1 / 8 + a / 4 - σ)
    (hshort : knotExponent g g.shortLimit < (1 - θ) * (1 / 8 + a / 4 - σ))
    (hgap : 2 * (θ + ξ) < ((3 * r / 4 - s) / 2) * (1 - θ))
    (hI : knotExponent g g.typeILimit + θ / 2 ≤ u) (hu : u ≤ 1) (hut : 2 * u < 1 + t)
    (hq : q ≤ (1 - θ) * s) (hqρ : q < ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ (out : ℝ × ℝ), x X / 4 ≤ out.1 → out.1 ≤ out.2 → out.2 ≤ 2 * x X →
      ∀ (z : ℝ) (Z : ℕ) (chart : NarrowFareyChart X) (p : ProbabilityWeight) {η : ℝ},
        p.HasSpanAtMost ((X : ℝ) * logScale X ^ C) → p.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 →
        0 < η → η ≤ 1 → (η ^ 2)⁻¹ ≤ (X : ℝ) ^ q →
        squareIntegral (S' p η ρ chart.toFareyChart) (fun α ↦ ∑ i ∈ sharpColumnIndices g,
          finiteTransform X (productFreePart (sharpColumnBranch g D X out i) z (x X ^ (θ / 2)) Z) α) ≤
          (X : ℝ) * logScale X ^ (-B) := by
  let J := sharpSingleIndices g
  have hpair := eventually_ds6_pairedFree_spectrum GRH g hg D hD (B := B + 1)
    hr hr' ha ha' hσ hρ' hs hsr hat htt hθ hρ.le hρ₁ hheight hC hξ hv hshort hgap
  have hsingle (j : SingleColumnIndex) (_ : j ∈ J) := eventually_ds6Single_freeSpectrum g hg D hD j.1 j.2
    (B := B + 1) hu hI hut ht hρ hqρ
  have hcal := eventually_spectrumWeight_calibration (C := C) (t := t) (zero_le_one.trans hC) hq
  filter_upwards [hpair, (eventually_all_finset J).mpr hsingle, eventually_ge_atTop (1 : ℕ),
    hcal, eventually_squareIntegral_sum_add_le J B] with X hpa hsi hX hcal hsum
  intro out hlo hle hhi z Z chart p η hspan hmass hη hη₁ hηq
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hlo' : 0 < out.1 := (show 0 < x X / 4 by exact div_pos hx (by norm_num)).trans_le hlo
  have hhi' : 0 < out.2 := hlo'.trans_le hle
  obtain ⟨hspan', hpm, hηp⟩ := hcal p hspan hmass hη hη₁ hηq
  let H := x X ^ (θ / 2)
  let U := S' p η ρ chart.toFareyChart
  let T (j : SingleColumnIndex) := finiteTransform X (productFreePart (singleColumnBranch g D X j.1 out j.2) z H Z)
  let P := finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z H n n)
  let M := (X : ℝ) * logScale X ^ (-(B + 1))
  have hsi' (j : SingleColumnIndex) (hj : j ∈ J) : squareIntegral U (T j) ≤ M :=
    hsi j hj out hlo' hhi' z H Z le_rfl chart p hη hspan' hηq hpm
  have hp : squareIntegral U P ≤ M := hpa out hlo hle hhi z Z chart p hspan hmass hη hη₁ hηp
  have heq : (fun α ↦ ∑ i ∈ sharpColumnIndices g,
      finiteTransform X (productFreePart (sharpColumnBranch g D X out i) z H Z) α) =
        fun α ↦ (∑ j ∈ J, T j α) + P α :=
    funext (sharpColumn_free_decomposition g hg D X Z out hlo' hhi' z H)
  rw [heq]
  exact hsum U T P (fun _ _ ↦ finiteTransform_memLp ..) (finiteTransform_memLp ..) hsi' hp

#print axioms eventually_ds6_sharp_freeSpectrum

end GoldbachT12.B1
