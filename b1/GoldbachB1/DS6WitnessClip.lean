import GoldbachB1.DS6ClippedMean
import Goldbach.DoubleSieve6ProfilesChain
import Goldbach.DoubleSieve6Data225Certificate

/-! Select the clipped decomposed tables of the pinned 29/225 certificate. -/

open Finset Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

abbrev WitnessRow (w : Witness) := Fin w.terms.length

def witnessClipsLeft (w : Witness) (i : WitnessRow w) : Bool :=
  match (w.terms.get i).slot with
  | .left => true
  | .right => false

/-- Certified tables and a common fine mesh for the existing DS6 row family. -/
structure ClippedWitness (w : Witness) (maxShift : ℝ) where
  mesh : ℕ
  mesh_pos : 0 < mesh
  leftShift : ℝ
  rightShift : ℝ
  leftShift_pos : 0 < leftShift
  rightShift_pos : 0 < rightShift
  leftShift_lt : leftShift < maxShift
  rightShift_lt : rightShift < maxShift
  leftShift_reciprocal : ∃ M : ℕ, 0 < M ∧ leftShift = 1 / (M : ℝ)
  rightShift_reciprocal : ∃ M : ℕ, 0 < M ∧ rightShift = 1 / (M : ℝ)
  table : WitnessRow w → Table
  valid_table : ∀ i, (table i).Valid
  left_table : ∀ i, witnessClipsLeft w i = true → (w.terms.get i).left = (table i).score w.leftGrid
  right_table : ∀ i, (!(witnessClipsLeft w i)) = true → (w.terms.get i).right = (table i).score w.rightGrid
  leftBound : WitnessRow w → ℝ
  rightBound : WitnessRow w → ℝ
  left_bound : ∀ i, UniformClippedScoreBound w.leftGrid (table i) (leftBound i) ∧
    |(w.terms.get i).left .prime| ≤ leftBound i ∧
      ∀ k ≤ 7, ∀ u : Fin k → ℝ, |(w.terms.get i).left (.composite k u)| ≤ leftBound i
  right_bound : ∀ i, UniformClippedScoreBound w.rightGrid (table i) (rightBound i) ∧
    |(w.terms.get i).right .prime| ≤ rightBound i ∧
      ∀ k ≤ 7, ∀ u : Fin k → ℝ, |(w.terms.get i).right (.composite k u)| ≤ rightBound i
  left_agreement : ClippedMeshAgreement w.leftGrid mesh leftShift
  right_agreement : ClippedMeshAgreement w.rightGrid mesh rightShift
  margin_pos : 0 < (w.margin : ℝ)
  guarded_mean : (w.margin : ℝ) ≤
    (∑ i : WitnessRow w, (w.terms.get i).coefficient *
      (typeMean w.exponent (clippedSideScore (witnessClipsLeft w i) w.leftGrid (table i)
        (w.terms.get i).left mesh leftShift) *
       typeMean w.exponent (clippedSideScore (!(witnessClipsLeft w i)) w.rightGrid (table i)
        (w.terms.get i).right mesh rightShift))) -
    boundaryConstant (fun i : WitnessRow w => (w.terms.get i).coefficient) leftBound rightBound *
      boundaryMass (typeMean w.exponent (fun _ => 1)) (typeMean w.exponent (fun _ => 1))
        (typeMean w.exponent (boundaryScore w.leftGrid mesh)) (typeMean w.exponent (boundaryScore w.rightGrid mesh))

theorem exists_witness_clipping {w : Witness} (hc : Certificate w) {μ : ℝ} (hμ : 0 < μ) :
    Nonempty (ClippedWitness w μ) := by
  have hRow (i : WitnessRow w) : TermRealizable w.leftGrid w.rightGrid (w.terms.get i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  choose D hD hDScore using fun i => (hRow i).decomposed
  have hL (i : WitnessRow w) (hi : witnessClipsLeft w i = true) :
      (w.terms.get i).left = (D i).score w.leftGrid := by
    have h := hDScore i
    cases hs : (w.terms.get i).slot with
    | left => simpa only [hs] using h
    | right => simp only [witnessClipsLeft, hs, Bool.false_eq_true] at hi
  have hR (i : WitnessRow w) (hi : (!(witnessClipsLeft w i)) = true) :
      (w.terms.get i).right = (D i).score w.rightGrid := by
    have h := hDScore i
    cases hs : (w.terms.get i).slot with
    | left => simp only [witnessClipsLeft, hs, Bool.not_true, Bool.false_eq_true] at hi
    | right => simpa only [hs] using h
  let price (e : Term RoughType RoughType) :=
    e.coefficient * (typeMean w.exponent e.left * typeMean w.exponent e.right)
  have hSum : (∑ i : WitnessRow w, price (w.terms.get i)) = (w.terms.map price).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (price ∘ w.terms.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hNet : (w.margin : ℝ) ≤ (∑ i : WitnessRow w, price (w.terms.get i)) - allowance := by
    rw [hSum]
    exact hc.margin.2
  obtain ⟨J, hJ, εL, εR, hεL, hεLμ, hεR, hεRμ, hLrep, hRrep, l, r, hl, hr, haL, haR, hm⟩ :=
    exists_ds6_clipped_guarded_mean hc.leftGrid hc.rightGrid hc.range.1 hc.range.2 D
      (fun i => (w.terms.get i).left) (fun i => (w.terms.get i).right)
      (fun i => (w.terms.get i).coefficient) (witnessClipsLeft w)
      (fun i => (hRow i).left) (fun i => (hRow i).right) hL hR hμ
      (by unfold allowance; positivity) hNet
  exact ⟨⟨J, hJ, εL, εR, hεL, hεR, hεLμ, hεRμ, hLrep, hRrep, D, hD, hL, hR, l, r, hl, hr, haL, haR,
    by exact_mod_cast hc.margin.1, hm⟩⟩

theorem compact225_clipping : Nonempty (ClippedWitness Goldbach.DS6.Finite.compact225 1) :=
  exists_witness_clipping Goldbach.DS6.Finite.compact225_certificate zero_lt_one

/-- The clipped decomposed tables on a fixed slot all use the same valid
refined grid. Its roughness exponent is still exactly `29/225`. -/
theorem compact225_clipped_tables {μ : ℝ} (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ)
    (s : Slot) :
    let w := Goldbach.DS6.Finite.compact225
    let g := w.gridIn s
    let ε := match s with
      | .left => W.leftShift
      | .right => W.rightShift
    ∃ M : ℕ, 0 < M ∧ ε = 1 / (M : ℝ) ∧ (compactClippedGrid M).Valid w.exponent ∧
      ∀ (i : WitnessRow w), (clippedTable (W.table i)).Valid ∧ ∀ u : RoughType,
        (clippedTable (W.table i)).score (compactClippedGrid M) u =
          scoreWithCutoffs g (W.table i) (g.typeILimit - ε) (g.shortLimit - ε) u := by
  dsimp only
  let ε := match s with
    | .left => W.leftShift
    | .right => W.rightShift
  have hGrid : Goldbach.DS6.Finite.compact225.gridIn s = Goldbach.DS6.Finite.compactGrid := by
    cases s <;> rfl
  have hShift : ∃ M : ℕ, 0 < M ∧ ε = 1 / (M : ℝ) := by
    cases s with
    | left => exact W.leftShift_reciprocal
    | right => exact W.rightShift_reciprocal
  obtain ⟨M, hM, hε⟩ := hShift
  refine ⟨M, hM, hε, compactClippedGrid_valid hM, fun i => ⟨clippedTable_valid (W.valid_table i), ?_⟩⟩
  intro u
  change _ = scoreWithCutoffs (Goldbach.DS6.Finite.compact225.gridIn s) (W.table i)
    ((Goldbach.DS6.Finite.compact225.gridIn s).typeILimit - ε)
    ((Goldbach.DS6.Finite.compact225.gridIn s).shortLimit - ε) u
  rw [hGrid, hε]
  exact compactClippedTable_score hM (W.table i) u

#print axioms exists_witness_clipping
#print axioms compact225_clipping
#print axioms compact225_clipped_tables

end

end GoldbachT12.B1
