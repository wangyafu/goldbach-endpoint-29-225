import GoldbachT12.Comparison.ProjectedSimplex
import GoldbachT12.Comparison.GrundmannMoller
import Mathlib.Tactic.FinCases

/-! One degree-two chamber from the locked T12 grid, replayed at the archive's mass precision. -/

open MeasureTheory
open scoped BigOperators
open Finset.Nat

namespace GoldbachT12.T12

noncomputable section

def degreeTwoSliceVertices : Fin 2 → Fin 2 → ℝ :=
  ![![78817/200000,121183/200000],![99/250,151/250]]

private def sliceCenters : Fin 2 → ℝ := ![158017/400000,241983/400000]

private def sliceSpreads : Fin 2 → ℝ := ![383/158017,383/241983]

private def sliceNodes : List (RationalSimplexNode 1) :=
  [⟨fun _ ↦ 3/4,2/3⟩,⟨fun _ ↦ 1/4,2/3⟩,⟨fun _ ↦ 1/2,-1/3⟩]

private theorem sliceDet : (simplexEdgeMatrix degreeTwoSliceVertices).det = 383/200000 := by
  rw [Matrix.det_fin_one]
  norm_num [simplexEdgeMatrix,degreeTwoSliceVertices]

theorem degreeTwoSlice_nondegenerate : (simplexEdgeMatrix degreeTwoSliceVertices).det ≠ 0 := by
  rw [sliceDet]
  norm_num

private theorem sliceMassOne (j : Fin 2) : ∑ i, degreeTwoSliceVertices j i = 1 := by
  fin_cases j <;> norm_num [degreeTwoSliceVertices,Fin.sum_univ_two]

private theorem sliceCenterPos (i : Fin 2) : 0 < sliceCenters i := by
  fin_cases i <;> norm_num [sliceCenters]

private theorem sliceWidth (j i : Fin 2) :
    |1-degreeTwoSliceVertices j i/sliceCenters i| ≤ sliceSpreads i := by
  fin_cases j <;> fin_cases i <;> norm_num [degreeTwoSliceVertices,sliceCenters,sliceSpreads]

private theorem sliceSpreadsLe (i : Fin 2) : sliceSpreads i ≤ 383/158017 := by
  fin_cases i <;> norm_num [sliceSpreads]

private theorem intFloor_of_bounds {x : ℝ} {z : ℤ} (hl : (z:ℝ) ≤ x) (hu : x < (z:ℝ)+1) : ⌊x⌋ = z := by
  have h := Int.floor_lt.mpr (show x < ((z+1:ℤ):ℝ) by exact_mod_cast hu)
  exact le_antisymm (by omega) (Int.le_floor.mpr hl)

private theorem intCeil_of_bounds {x : ℝ} {z : ℤ} (hl : (z:ℝ)-1 < x) (hu : x ≤ (z:ℝ)) : ⌈x⌉ = z := by
  have h := Int.lt_ceil.mpr (show ((z-1:ℤ):ℝ) < x by exact_mod_cast hl)
  exact le_antisymm (Int.ceil_le.mpr hu) (by omega)

private theorem sliceDensity_eval (x : Fin 1 → ℝ) : simplexReciprocalDensity degreeTwoSliceVertices x =
    ((78817/200000:ℝ)+(383/200000)*x 0)⁻¹*((121183/200000:ℝ)-(383/200000)*x 0)⁻¹ := by
  simp only [simplexReciprocalDensity,Fin.prod_univ_two]
  congr 2 <;> simp [affineSimplexCoordinate,barycentric,Fin.sum_univ_two,degreeTwoSliceVertices] <;> ring

private theorem sliceNodeFloorThreeQuarter :
    ⌊(10^26:ℝ)*simplexReciprocalDensity degreeTwoSliceVertices (fun _ ↦ 3/4)⌋ = 418262703468779649123374694 := by
  rw [sliceDensity_eval]
  apply intFloor_of_bounds <;> norm_num

private theorem sliceNodeFloorQuarter :
    ⌊(10^26:ℝ)*simplexReciprocalDensity degreeTwoSliceVertices (fun _ ↦ 1/4)⌋ = 418614624963194222366783186 := by
  rw [sliceDensity_eval]
  apply intFloor_of_bounds <;> norm_num

private theorem sliceNodeFloorHalf :
    ⌊(10^26:ℝ)*simplexReciprocalDensity degreeTwoSliceVertices (fun _ ↦ 1/2)⌋ = 418438188910839834604793821 := by
  rw [sliceDensity_eval]
  apply intFloor_of_bounds <;> norm_num

private theorem sliceEstimate : simplexFloorEstimate degreeTwoSliceVertices sliceNodes (10^26) =
    418438822651035969458507313/100000000000000000000000000 := by
  unfold simplexFloorEstimate
  change (∑ i : Fin 3, _) = _
  rw [Fin.sum_univ_three]
  simp only [sliceNodes, Fin.val_zero,Fin.val_one,show (Fin.val (2:Fin 3)) = 2 from rfl,
    List.getElem_cons_zero,List.getElem_cons_succ,Rat.cast_ofNat,Rat.cast_div,Rat.cast_neg,Rat.cast_one]
  rw [sliceNodeFloorThreeQuarter,sliceNodeFloorQuarter,sliceNodeFloorHalf]
  norm_num

private theorem sliceHomogeneous : completeHomogeneous sliceSpreads 4 =
    187378724267610906138874894256641/2137738977313713438678857096950605229629441 := by
  have h : antidiagonalTuple 2 4 = {![0,4],![1,3],![2,2],![3,1],![4,0]} := by decide +kernel
  rw [completeHomogeneous,h]
  have h0 : ![0,4] ∉ ({![1,3],![2,2],![3,1],![4,0]} : Finset (Fin 2 → ℕ)) := by decide +kernel
  have h1 : ![1,3] ∉ ({![2,2],![3,1],![4,0]} : Finset (Fin 2 → ℕ)) := by decide +kernel
  have h2 : ![2,2] ∉ ({![3,1],![4,0]} : Finset (Fin 2 → ℕ)) := by decide +kernel
  have h3 : ![3,1] ∉ ({![4,0]} : Finset (Fin 2 → ℕ)) := by decide +kernel
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
  norm_num [powerMonomial,Fin.prod_univ_two,sliceSpreads]

private theorem sliceError : simplexErrorBudget sliceNodes sliceCenters sliceSpreads 4 (383/158017) (10^26) =
    23984476706254196393295437178754075577125012078643996722734822266783861 /
      24451167042834241654627500724718639803364089336007031660000000000000000000000000 := by
  unfold simplexErrorBudget
  have hW : (∑ i : Fin sliceNodes.length, |(sliceNodes[i.val].weight:ℝ)|) = 5/3 := by
    change (∑ i : Fin 3, _) = _
    rw [Fin.sum_univ_three]
    norm_num [sliceNodes]
  simp only [sliceHomogeneous,hW]
  norm_num [Fin.prod_univ_two,sliceCenters]

theorem degreeTwoSlice_archived_mass :
    801310345188888970830394/100000000000000000000000000 ≤
      (∫ y in projectedSimplexMap degreeTwoSliceVertices degreeTwoSlice_nondegenerate '' coordinateSimplex 1 1,
        ∏ i, (completeProjectedPoint y i)⁻¹) ∧
    (∫ y in projectedSimplexMap degreeTwoSliceVertices degreeTwoSlice_nondegenerate '' coordinateSimplex 1 1,
        ∏ i, (completeProjectedPoint y i)⁻¹) ≤
      801310345564578792195689/100000000000000000000000000 := by
  have h := projectedSimplex_mass_enclosure degreeTwoSliceVertices degreeTwoSlice_nondegenerate sliceMassOne
    sliceCenters sliceSpreads (R := 383/158017) (scale := 10^26) 4 sliceCenterPos (by norm_num)
    (by norm_num) sliceWidth sliceSpreadsLe (by norm_num) (by norm_num)
    (nodes := sliceNodes) (by decide +kernel) (by decide +kernel)
  dsimp only at h
  rw [sliceEstimate,sliceError,sliceDet,abs_of_pos (by norm_num : (0:ℝ) < 383/200000)] at h
  have hlo : ⌊((418438822651035969458507313/100000000000000000000000000:ℝ) -
    23984476706254196393295437178754075577125012078643996722734822266783861 /
    24451167042834241654627500724718639803364089336007031660000000000000000000000000) *
    (383/200000/(Nat.factorial 1:ℝ))*10^26⌋ = 801310345188888970830394 := by
    apply intFloor_of_bounds <;> norm_num
  have hhi : ⌈((418438822651035969458507313/100000000000000000000000000:ℝ) +
    23984476706254196393295437178754075577125012078643996722734822266783861 /
    24451167042834241654627500724718639803364089336007031660000000000000000000000000) *
    (383/200000/(Nat.factorial 1:ℝ))*10^26⌉ = 801310345564578792195689 := by
    apply intCeil_of_bounds <;> norm_num
  rw [hlo,hhi] at h
  norm_num at h ⊢
  exact h

#print axioms degreeTwoSlice_archived_mass

end
end GoldbachT12.T12
