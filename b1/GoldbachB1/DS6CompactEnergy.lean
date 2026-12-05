import GoldbachB1.AggregateEnergy
import GoldbachB1.AnchoredSumEndpoint
import GoldbachB1.DS6SharpMixed

/-! The clipped DS6 witness gives the sum endpoint by way of the lower-quarter
energy estimate. That estimate uses precisely the weights in its coefficient gap. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS6

namespace GoldbachT12.B1

open Endpoint L15 L16

theorem compact225_sumEndpoint_of_zerosOnLine (H : DirichletLZerosOnLine) : SumEndpoint (29 / 225) := by
  let w := Goldbach.DS6.Finite.compact225
  obtain ⟨W⟩ := compact225_clipping
  let p := compactWholeRecord (1 / 1000) (by norm_num) (by norm_num)
  let B := W.branches (w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos)
  let F (X : ℕ) (i : w.GuardedIndex) := signedCenteredTransform (B i) p.primeSide X
  let V (X : ℕ) (i : w.GuardedIndex) := decomposedTransform (B i) X
  letI : Nonempty w.GuardedIndex := ⟨Sum.inr false⟩
  obtain ⟨b, hb, hGap⟩ := compact225_clipped_fourierGap H W p.primeSide p.nu_eq
  obtain ⟨K, hK, hWhole⟩ := compact225_clipped_wholeCircle H W p
  have hPoint X n (hn : n ∈ sumQuarter X b 0) : (X : ℤ) ≤ n ∧ n ≤ 2 * X :=
    fewSums_bounds (mem_filter.mp hn).1
  have hm : 0 < (w.margin : ℝ) / 20 := div_pos W.margin_pos (by norm_num)
  obtain ⟨c, C, hc, hC, hEnergy⟩ := eventually_energy_of_row_mixed
    (fun X ↦ sumQuarter X b 0) F V (fun _ _ ↦ finiteTransform_memLp ..) (fun _ _ ↦ finiteTransform_memLp ..)
    hPoint hK.le hm hGap (hWhole.mono fun _ h i ↦ (h i).2) (fun i ↦ eventually_compact225_row_mixed H W p i)
  exact sum_endpoint_of_lower_quarter_energy hb hc hC (by norm_num) hEnergy

#print axioms compact225_sumEndpoint_of_zerosOnLine

end GoldbachT12.B1
