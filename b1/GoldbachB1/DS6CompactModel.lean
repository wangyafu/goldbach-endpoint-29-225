import GoldbachB1.DS6ClippedPhysical
import GoldbachB1.DS6ClosedQuarterModel
import Goldbach.DoubleSieve6GapAssembly

/-! Model inputs for the clipped compact certificate and its exact guarded branches. -/

open Finset Filter Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

open private guardSlot from Goldbach.DoubleSieve6GapGuard

private def clippedModelScore {w : Witness} {μ : ℝ} (W : ClippedWitness w μ) (i : w.GuardedIndex) :
    RoughType → ℝ :=
  match i with
  | .inl j => W.decomposedScore j
  | .inr _ => fun _ => 1

private theorem clippedModel_mean_eq {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) :
    (w.margin : ℝ) ≤ ∑ i, (W.branches ρ i).coefficient *
      (typeMean w.exponent (clippedModelScore W i) * typeMean w.exponent (w.wholeTypeScore W.mesh i)) := by
  refine W.guarded_mean.trans_eq ?_
  rw [Fintype.sum_sum_type]
  have hMain (i : w.Index) :
      (W.branches ρ (.inl i)).coefficient *
        (typeMean w.exponent (clippedModelScore W (.inl i)) *
         typeMean w.exponent (w.wholeTypeScore W.mesh (.inl i))) =
      (w.terms.get i).coefficient *
        (typeMean w.exponent (clippedSideScore (witnessClipsLeft w i) w.leftGrid
          (W.table i) (w.terms.get i).left W.mesh W.leftShift) *
         typeMean w.exponent (clippedSideScore (!(witnessClipsLeft w i)) w.rightGrid
          (W.table i) (w.terms.get i).right W.mesh W.rightShift)) := by
    cases hs : (w.terms.get i).slot <;>
      simp only [ClippedWitness.branches, Witness.guardedBranches, clippedModelScore,
        ClippedWitness.decomposedScore, Witness.wholeTypeScore, Witness.gridIn, Term.scoreIn,
        Slot.other, clippedSideScore, witnessClipsLeft, Witness.termAt, hs, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, if_true, if_false] <;> ring
  rw [sum_congr rfl (fun i _ ↦ hMain i)]
  simp only [Fintype.sum_bool, ClippedWitness.branches, Witness.guardedBranches, guardSlot,
    clippedModelScore, Witness.wholeTypeScore, Slot.other, Witness.gridIn, Bool.true_eq, Bool.false_eq_true,
    if_false, if_true, boundaryMass, Witness.guardConstant, Witness.termAt]
  ring

/-- The exact clipped rows use the inherited whole profiles and the refined
grids for the sharp subinterval and congruence-class model of each slot. -/
theorem compact225_clipped_modelInputs (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) :
    let w := Goldbach.DS6.Finite.compact225
    let hc := Goldbach.DS6.Finite.compact225_certificate
    let B := W.branches (w.guardedProfiles H hc W.mesh_pos)
    ∃ M : ∀ i, ModelInput (B i) (w.exponent : ℝ),
      (w.margin : ℝ) ≤ ∑ i, (B i).coefficient * ((M i).mean * (M i).boxedMean) := by
  let w := Goldbach.DS6.Finite.compact225
  let hc := Goldbach.DS6.Finite.compact225_certificate
  let ρ := w.guardedProfiles H hc W.mesh_pos
  let B := W.branches ρ
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at h ⊢
    exact h
  obtain ⟨l, _, _, hl, hLeft⟩ := compact225_clipped_tables W .left
  obtain ⟨r, _, _, hr, hRight⟩ := compact225_clipped_tables W .right
  have hGrid (i : w.GuardedIndex) : ∃ g : Grid, g.Valid w.exponent ∧ ChamberScore g (clippedModelScore W i) := by
    cases i with
    | inl j =>
      cases hs : (Goldbach.DS6.Finite.compact225.termAt j).slot with
      | left =>
        refine ⟨compactClippedGrid l, hl, ?_⟩
        have he : clippedModelScore W (.inl j) = (clippedTable (W.table j)).score (compactClippedGrid l) := by
          simp only [clippedModelScore, ClippedWitness.decomposedScore, hs]
          exact funext fun u ↦ ((hLeft j).2 u).symm
        rw [he]
        exact @Goldbach.DS6.table_chamberScore _ _ hl (clippedTable (W.table j))
      | right =>
        refine ⟨compactClippedGrid r, hr, ?_⟩
        have he : clippedModelScore W (.inl j) = (clippedTable (W.table j)).score (compactClippedGrid r) := by
          simp only [clippedModelScore, ClippedWitness.decomposedScore, hs]
          exact funext fun u ↦ ((hRight j).2 u).symm
        rw [he]
        exact @Goldbach.DS6.table_chamberScore _ _ hr (clippedTable (W.table j))
    | inr j => exact ⟨w.leftGrid, hc.leftGrid, fun _ ↦ rfl⟩
  choose g hValid hChamber using hGrid
  have hWhole (i : w.GuardedIndex) := guarded_wholeInputs H hc W.mesh_pos W.leftBound W.rightBound i
  let M (i : w.GuardedIndex) : ModelInput (B i) (w.exponent : ℝ) :=
    { sharp := sharpScore (B i).slot (w.exponent : ℝ) (clippedModelScore W i)
      mean := typeMean w.exponent (clippedModelScore W i)
      boxedMean := typeMean w.exponent (w.wholeTypeScore W.mesh i)
      decomposed_eq := by cases i <;> intros <;> rfl
      subinterval := sharpScore_mean H (hValid i) hc.range.1 hc.range.2 (hChamber i) _
      classes := sharpScore_classEstimate (hChamber i) _ ht
      regular := by cases i <;> exact (hWhole _).1
      uniform := by cases i <;> exact (hWhole _).2.1 }
  exact ⟨M, clippedModel_mean_eq W ρ⟩

theorem compact225_clipped_modelLowerBound (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : SRParams) (hp : srNu p = 1 / 30) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, Even n → X ≤ n → n ≤ X + X / 4 →
      (w.margin : ℝ) / 10 * x X ≤ ∑ i, (W.branches ρ i).coefficient * (W.branches ρ i).modelValue p X n := by
  obtain ⟨M, hM⟩ := compact225_clipped_modelInputs H W
  refine modelLowerBound_closedQuarter H _ p hp ?_ W.margin_pos M hM
  change (1 / 8 : ℝ) < ((29 / 225 : ℚ) : ℝ)
  norm_num

#print axioms compact225_clipped_modelInputs
#print axioms compact225_clipped_modelLowerBound

end

end GoldbachT12.B1
