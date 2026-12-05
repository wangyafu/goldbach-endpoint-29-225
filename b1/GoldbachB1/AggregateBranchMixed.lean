import GoldbachB1.AggregateProductError
import GoldbachB1.AggregateSchurBudgets
import GoldbachB1.AggregateTupleSpectrum
import GoldbachB1.FareyCharts

/-! The growing-order Schur estimate for uniformly admissible slices of a
finite family of rough-prime branches. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16 L22

theorem eventually_mixedIntegral_of_roughBranches {ι κ : Type*} {d b : ι → ℕ}
    (J : Finset ι) (admissible : ℕ → κ → Prop) (F : ℕ → Torus → ℂ) (W : ℕ → κ → Torus → ℂ)
    (branches : ℕ → κ → ∀ j : ι, RoughPrimeBranch (d j) (b j))
    {dmax bmax : ℕ} (hbmax : 0 < bmax)
    (hshape : ∀ j ∈ J, d j ≤ dmax ∧ 0 < b j ∧ b j ≤ bmax)
    {C K ρ t δ e G r q : ℝ} (hC : 2 ≤ C) (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hJ : ∑ j ∈ J, 9 * (b j : ℝ) ≤ K)
    (hCL : ∀ j ∈ J, (2 ^ (2 * d j) - 1 : ℕ) + 3 ≤ 2 * C)
    (ht : 0 < t) (hδ : 0 < δ) (hr : 0 < r) (hq : 0 < q) (hqt : q < t)
    (hρ : 2 * e + q < ρ) (he : 2 * e + q < t)
    (hSlice : ∀ᶠ X : ℕ in atTop, ∀ (chart : NarrowFareyChart X) (I : κ), admissible X I →
      ∃ v : CenteredSlice X C K ρ t δ e,
        v.chart.toFareyChart = chart.toFareyChart ∧ v.F = F X ∧ v.W = W X I)
    (hScale : ∀ᶠ X : ℕ in atTop, ∀ I : κ, admissible X I →
      ∀ j ∈ J, ‖(branches X I j).scale‖ ≤ G * logScale X)
    (hDecomp : ∀ᶠ X : ℕ in atTop, ∀ I : κ, admissible X I → ∀ α,
      W X I α = ∑ j ∈ J, finiteTransform X ((branches X I j).originalWeight (roughCutoff X t)) α)
    (hFree : ∀ᶠ X : ℕ in atTop, ∀ I : κ, admissible X I →
      ∀ (z : ℝ) (Z : ℕ) (chart : NarrowFareyChart X) (p : ProbabilityWeight) {η : ℝ},
        p.HasSpanAtMost ((X : ℝ) * logScale X ^ C) → p.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 →
        0 < η → η ≤ 1 → (η ^ 2)⁻¹ ≤ (X : ℝ) ^ q →
        squareIntegral (S' p η ρ chart.toFareyChart) (fun α ↦ ∑ j ∈ J,
          finiteTransform X (productFreePart (branches X I j) z ((X : ℝ) ^ r) Z) α) ≤
          X * logScale X ^ (-(C + 6))) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, growthWindow X c k → ∀ A : Finset ℤ, ∀ hA : A.Nonempty,
        (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2 * X) →
        (tupleProbability hA k).squareMass ≤ (X : ℝ) ^ (-t) *
          logScale X ^ (-(rowThresholdExponent C + 1 + 10 * (k : ℝ))) →
        ∀ I : κ, admissible X I →
          mixedIntegral (S (tupleProbability hA k) ((logScale X ^ (-5 : ℝ)) ^ k))
            (F X) (W X I) ≤ B * X / logScale X := by
  obtain ⟨c₀, hc₀, hError⟩ := eventually_aggregateProductError dmax bmax J.card hbmax
    (r := r) (t := t) (B := C + 6) (A := G) hr ht (by linarith) hG
  obtain ⟨c, hc, hGrowth⟩ := growth_parameters (D := shortSideExponent C + 1)
    (by unfold shortSideExponent; linarith) hc₀ hq
  have hCutoff := eventually_schurCutoff hC ht hqt
  obtain ⟨B, hB, hMix⟩ := l15_scaledPrimeSchurClosure (Σ _ : ι, RectangleIndex)
    (C := C) (K := K) (ρ := ρ) (ν := t) (θ := t) (δ := δ) (e := e) (s := q)
    (by linarith) hK hqt hδ hρ he
  refine ⟨B, c, hB, hc, ?_⟩
  filter_upwards [hSlice, hScale, hDecomp, hFree, hError, hGrowth, hMix, hCutoff, eventually_ge_atTop (1 : ℕ),
    tendsto_logScale.eventually_ge_atTop 8, tendsto_logScale.eventually_ge_atTop (2 * G ^ 2)] with
    X hSlice hScale hDecomp hFree hError hGrowth hMix hCutoff hX hL₈ hLG
  intro k hk A hA hInterval hmass I hI
  let P := tupleProbability hA k
  let L := logScale X
  let η := (L ^ (-5 : ℝ)) ^ k
  let z := L ^ (shortSideExponent C + 1) * (η ^ 2)⁻¹
  let Z := roughCutoff X t
  let chart := narrowFareyChart X hX
  have hL := logScale_one_le hX
  obtain ⟨hkL, hη, hη₁, hηq, hz₂, hzr⟩ := hGrowth k hk
  obtain ⟨hz, hshortSide, hdiag⟩ := hCutoff hηq
  obtain ⟨hspan, hmassIff⟩ := tupleProbability_scaled_budget (C := C) (t := t) hX (by linarith) hkL hA hInterval
  have hm := hmassIff.mp hmass
  have hmLoose : P.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 := hm.trans (by
    have hlog : L ^ (-rowThresholdExponent C - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by unfold rowThresholdExponent; linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (Nat.cast_nonneg X) _)) (sq_nonneg η))
  have hmCore : P.squareMass ≤ (X : ℝ) ^ (-t) := hmLoose.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hη.le hη₁ (n := 2)) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  have hmDiag : P.squareMass ≤ η ^ 2 * (4 * (Z : ℝ) * L ^ rowThresholdExponent C)⁻¹ := hm.trans (by
    rw [mul_comm (η ^ 2)]
    exact mul_le_mul_of_nonneg_right hdiag (sq_nonneg η))
  obtain ⟨v, hvChart, hvF, hvW⟩ := hSlice chart I hI
  have hscale := hScale I hI
  have hFree' := hFree I hI z Z chart P hspan hmLoose hη hη₁ hηq
  have hError' := hError Z z (Nat.le_ceil _) hz₂ hzr J d b le_rfl hshape (branches X I) hscale
  have hthin : squareIntegral (S' P η ρ v.chart.toFareyChart)
      (aggregateBranchRemainder J (branches X I) X Z z ((X : ℝ) ^ r)) ≤ K * X * L ^ (-C - 4) := by
    rw [hvChart]
    exact aggregateBranchRemainder_square J (branches X I) (by linarith) hK _ hFree' hError'
  have hdecomp (α : Torus) : v.W α = ∑ j ∈ J, finiteTransform X ((branches X I j).originalWeight Z) α := by
    rw [hvW]
    exact hDecomp I hI α
  let data := v.toScaledPrimeSchur J (branches X I) hX hC hK hJ hCL hL₈ hLG hscale hdecomp
    P hη hη₁ hηq hspan hmCore hmDiag hz hshortSide hthin
  have h := hMix data
  change mixedIntegral (S P η) v.F v.W ≤ B * X / L at h
  rw [hvF, hvW] at h
  exact h

#print axioms eventually_mixedIntegral_of_roughBranches

end GoldbachT12.B1
