import GoldbachB1.ContinuousSpectrum
import GoldbachB1.WideArcBridge
import Goldbach.DoubleSieve5TypeI2ShellIntegrals

/-! The B1 real chart assignment has the geometry and exact height integral
required by the upstream retained shell. -/

open Function MeasureTheory
open Goldbach.DoubleSieve5TypeI2Shell

namespace GoldbachT12.B1

theorem upstreamWideArc_wide {X : ℕ} (chart : WideFareyChart X) (x : ℝ) :
    Goldbach.DS5Plan.ArcWide X x (upstreamWideArc chart x) :=
  upstreamWideArc_spec chart x

theorem liftCircleSet_wideCharts {X : ℕ} (hX : 4 ≤ X) (chart : WideFareyChart X)
    {S : Set Torus} (hS : MeasurableSet S) {R : ℝ} (hR : ∀ α ∈ S, R ≤ chart.height α) :
    ∃ U : wideCentres X → Set ℝ,
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = liftCircleSet S ∧ (∀ i, U i ⊆ wideCell X R i.val) ∧
      (∑ i, ∫ x in U i, ((X : ℝ) / chartHeight X i.val.1 (x - centre i.val))^2) =
        ∫ α in S, ((X : ℝ) / chart.height α)^2 ∂haar := by
  let index := upstreamWideIndex chart
  let U (i : wideCentres X) := liftCircleSet S ∩ index ⁻¹' {i.val}
  have hselected (x : ℝ) (hx : x ∈ liftCircleSet S) :
      index x ∈ wideCentres X ∧ x - centre (index x) = (upstreamWideArc chart x).β :=
    arcWide_centre hX hx.1 (upstreamWideArc_wide chart x)
  obtain ⟨hm, hdis, hu, hsum⟩ := liftCircleSet_partition (I := wideCentres X) hS index
    (measurable_upstreamWideIndex chart) Subtype.val Subtype.val_injective
    (fun x hx ↦ ⟨⟨index x, (hselected x hx).1⟩, rfl⟩)
  have hheight (i : wideCentres X) {y : ℝ} (hy : y ∈ U i) :
      chartHeight X i.val.1 (y - centre i.val) = chart.height (y : Torus) := by
    have hi : index y = i.val := hy.2
    rw [← hi, (hselected y hy.1).2]
    exact upstreamWideArc_height chart y
  refine ⟨U, hm, hdis, hu, ?_, ?_⟩
  · intro i y hy
    have hi : index y = i.val := hy.2
    refine ⟨?_, ?_⟩
    · rw [← hi, (hselected y hy.1).2]
      exact (upstreamWideArc_spec chart y).2.2.2.2.1
    · change R ≤ chartHeight X i.val.1 (y - centre i.val)
      rw [hheight i hy]
      exact hR _ hy.1.2
  · calc
      _ = ∑ i, ∫ y in U i, ((X : ℝ) / chart.height (y : Torus))^2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact setIntegral_congr_fun (hm i) (fun y hy ↦ by rw [hheight i hy])
      _ = _ := hsum (measurable_reciprocal_height_square chart.toFareyChart)
        (integrable_reciprocal_height_square chart.toFareyChart)

#print axioms upstreamWideArc_wide
#print axioms liftCircleSet_wideCharts

end GoldbachT12.B1
