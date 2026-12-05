import GoldbachB1.DS6WitnessClip
import GoldbachT12.L16_PrimeStopping
import GoldbachT12.LogScale
import Goldbach.DoubleSieve6GapGuard
import Batteries.Tactic.OpenPrivate

/-! Pointwise comparison of the clipped DS6 arithmetic weights. -/

open Finset Filter Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

open private roughRamp_nonneg roughRamp_support score_value_bounds boxScore_eq_of_interior
  guardSlot sum_terms from Goldbach.DoubleSieve6GapGuard

def ClippedWitness.decomposedScore {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (i : w.Index) : RoughType → ℝ :=
  match (w.termAt i).slot with
  | .left => scoreWithCutoffs w.leftGrid (W.table i)
      (w.leftGrid.typeILimit - W.leftShift) (w.leftGrid.shortLimit - W.leftShift)
  | .right => scoreWithCutoffs w.rightGrid (W.table i)
      (w.rightGrid.typeILimit - W.rightShift) (w.rightGrid.shortLimit - W.rightShift)

def ClippedWitness.branches {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) (i : w.GuardedIndex) : Branch :=
  let b := w.guardedBranches W.mesh W.leftBound W.rightBound ρ i
  match i with
  | .inl j =>
    { b with
      decomposed := rampedWeight (w.termAt j).slot
        (sharpScore (w.termAt j).slot (w.exponent : ℝ) (W.decomposedScore j)) }
  | .inr _ => b

def ClippedWitness.physicalKernel {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) (X n m : ℕ) : ℝ :=
  ∑ i, (W.branches ρ i).coefficient * (W.branches ρ i).physicalValue X n m

theorem ClippedWitness.decomposed_zero_gt {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) (i : w.GuardedIndex) {X n : ℕ} (hX : 0 < X) (hn : X < n) :
    (W.branches ρ i).decomposed X n = 0 := by
  have hCut (s : Slot) : commonCutoff s X n = 0 := by
    by_contra! h
    exact (not_le_of_gt hn) (cutoff_window_support s hX h).2
  cases i <;> simp [ClippedWitness.branches, Witness.guardedBranches, roughRamp, rampedWeight, hCut]

private def leftValue {w : Witness} {μ : ℝ} (W : ClippedWitness w μ) (X n : ℕ) (i : w.Index) : ℝ :=
  match (w.termAt i).slot with
  | .left => W.decomposedScore i (Pieces.arithmeticType n)
  | .right => arithmeticBoxScore w.leftGrid W.mesh (w.termAt i).left X n

private def rightValue {w : Witness} {μ : ℝ} (W : ClippedWitness w μ) (X m : ℕ) (i : w.Index) : ℝ :=
  match (w.termAt i).slot with
  | .left => arithmeticBoxScore w.rightGrid W.mesh (w.termAt i).right X m
  | .right => W.decomposedScore i (Pieces.arithmeticType m)

private theorem physicalKernel_factor {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) (X n m : ℕ) :
    W.physicalKernel ρ X n m =
      roughRamp .left (w.exponent : ℝ) X n * roughRamp .right (w.exponent : ℝ) X m *
        ((∑ i, (w.termAt i).coefficient * (leftValue W X n i * rightValue W X m i)) -
          w.guardConstant W.leftBound W.rightBound *
            ((if arithmeticBoundary w.leftGrid W.mesh X n then 1 else 0) +
             (if arithmeticBoundary w.rightGrid W.mesh X m then 1 else 0))) := by
  unfold ClippedWitness.physicalKernel
  rw [Fintype.sum_sum_type]
  let wL := roughRamp .left (w.exponent : ℝ) X n
  let wR := roughRamp .right (w.exponent : ℝ) X m
  let C := w.guardConstant W.leftBound W.rightBound
  let hL := arithmeticBoundary w.leftGrid W.mesh X n
  let hR := arithmeticBoundary w.rightGrid W.mesh X m
  have hMain (i : w.Index) : (W.branches ρ (.inl i)).coefficient *
      (W.branches ρ (.inl i)).physicalValue X n m =
      wL * wR * ((w.termAt i).coefficient * (leftValue W X n i * rightValue W X m i)) := by
    cases hs : (w.termAt i).slot <;>
      simp only [ClippedWitness.branches, Witness.guardedBranches, hs, Branch.physicalValue, Term.scoreIn,
        Slot.other, Witness.gridIn, ramped_sharpScore_eq, wL, wR, leftValue, rightValue] <;> ring
  have hGuard (i : Bool) : (W.branches ρ (.inr i)).coefficient *
      (W.branches ρ (.inr i)).physicalValue X n m =
      -(wL * wR) * (C * if i then (if hR then 1 else 0) else (if hL then 1 else 0)) := by
    cases i <;> simp [ClippedWitness.branches, Witness.guardedBranches, guardSlot, Branch.physicalValue,
      Slot.other, Witness.gridIn, wL, wR, C, hL, hR] <;> ring
  simp_rw [hMain, hGuard, ← mul_sum]
  simp only [Fintype.sum_bool, Bool.true_eq, Bool.false_eq_true, if_true, if_false]
  dsimp only [wL, wR, C, hL, hR]
  ring

private theorem clipped_score_bound {g : Grid} {D : Table} {ε B : ℝ} (h : UniformClippedScoreBound g D B) :
    ScoreBound (scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε)) B :=
  ⟨h.1, h.2.1, fun k hk u ↦ h.2.2 _ _ k hk u⟩

private theorem clippedScore_arithmetic_interior {g : Grid} {J X n : ℕ} {ε : ℝ}
    (h : ClippedMeshAgreement g J ε) (hn : n.primeFactorsList.length ≤ 7)
    (hCell : DS5Profile.relativePrimeVector n ∈ enlargedCell g (arithmeticCell J X n))
    (hGuard : arithmeticBoundary g J X n = false) (D : Table) :
    scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε) (Pieces.arithmeticType n) =
      D.score g (Pieces.arithmeticType n) := by
  by_cases hp : n.Prime
  · rw [Pieces.arithmeticType, if_pos hp]
    rfl
  · have hM : ¬ cellMarked g (arithmeticCell J X n) := by simpa [arithmeticBoundary, hp] using hGuard
    rw [Pieces.arithmeticType, if_neg hp]
    exact h _ hn _ hM _ hCell D

private theorem leftValue_prime {w : Witness} {μ : ℝ} (W : ClippedWitness w μ) (X n : ℕ)
    (hn : n.Prime) (i : w.Index) : leftValue W X n i = (w.termAt i).left .prime := by
  cases hs : (w.termAt i).slot with
  | left =>
    have hTable : (w.termAt i).left = (W.table i).score w.leftGrid := W.left_table i (by
      change (match (w.termAt i).slot with | .left => true | .right => false) = true
      simp [hs])
    rw [hTable]
    simp [leftValue, ClippedWitness.decomposedScore, hs, Pieces.arithmeticType, hn, scoreWithCutoffs, Table.score]
  | right => simp [leftValue, hs, arithmeticBoxScore, hn]

private theorem rightValue_prime {w : Witness} {μ : ℝ} (W : ClippedWitness w μ) (X n : ℕ)
    (hn : n.Prime) (i : w.Index) : rightValue W X n i = (w.termAt i).right .prime := by
  cases hs : (w.termAt i).slot with
  | left => simp [rightValue, hs, arithmeticBoxScore, hn]
  | right =>
    have hTable : (w.termAt i).right = (W.table i).score w.rightGrid := W.right_table i (by
      change (!(match (w.termAt i).slot with | .left => true | .right => false)) = true
      simp [hs])
    rw [hTable]
    simp [rightValue, ClippedWitness.decomposedScore, hs, Pieces.arithmeticType, hn, scoreWithCutoffs, Table.score]

private theorem roughRamp_le_log (s : Slot) (t : ℝ) (X n : ℕ) :
    roughRamp s t X n ≤ Real.log X := by
  unfold roughRamp rampedWeight sharpScore
  split_ifs
  · simp only [mul_one]
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg X) (cutoff_le_one s X n)
  · simpa only [zero_mul] using Real.log_natCast_nonneg X

/-- The actual decomposed weights, including the two rough guards, have a
common pointwise logarithmic bound for the whole-circle Parseval estimate. -/
theorem ClippedWitness.exists_decomposed_abs_bound {w : Witness} {μ : ℝ} (hc : Certificate w)
    (W : ClippedWitness w μ) (ρ : w.GuardedIndex → DSWeight) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 3 ≤ X → ∀ i : w.GuardedIndex, ∀ n : ℕ,
      |(W.branches ρ i).decomposed X n| ≤ D * logScale X := by
  let D := 1 + ∑ i : w.Index, (W.leftBound i + W.rightBound i)
  have hl (i : w.Index) : 0 ≤ W.leftBound i := (W.left_bound i).1.1
  have hr (i : w.Index) : 0 ≤ W.rightBound i := (W.right_bound i).1.1
  have hsum : 0 ≤ ∑ i : w.Index, (W.leftBound i + W.rightBound i) :=
    sum_nonneg fun i _ ↦ add_nonneg (hl i) (hr i)
  have hD : 1 ≤ D := le_add_of_nonneg_right hsum
  have hPair (i : w.Index) : W.leftBound i + W.rightBound i ≤ D :=
    (single_le_sum (s := (univ : Finset w.Index)) (fun j _ ↦ add_nonneg (hl j) (hr j)) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at h ⊢
    exact h
  refine ⟨D, zero_lt_one.trans_le hD, fun X hX i n ↦ ?_⟩
  have hLog : Real.log (X : ℝ) ≤ logScale X := by
    linarith only [L16.logScale_log_ge (show 0 < X by omega)]
  have hL : 0 ≤ logScale X := (by norm_num : (0 : ℝ) ≤ 1).trans (logScale_one_le (by omega))
  cases i with
  | inr j =>
    let s := guardSlot j
    change |roughRamp s (w.exponent : ℝ) X n| ≤ D * logScale X
    rw [abs_of_nonneg (roughRamp_nonneg ..)]
    exact ((roughRamp_le_log s _ _ _).trans hLog).trans (le_mul_of_one_le_left hL hD)
  | inl j =>
    let s := (w.termAt j).slot
    let R := roughRamp s (w.exponent : ℝ) X n
    change |rampedWeight s (sharpScore s (w.exponent : ℝ) (W.decomposedScore j)) X n| ≤ _
    rw [ramped_sharpScore_eq]
    change |R * W.decomposedScore j (Pieces.arithmeticType n)| ≤ _
    by_cases hz : R = 0
    · simp [hz, mul_nonneg (zero_le_one.trans hD) hL]
    rw [abs_mul, abs_of_nonneg (roughRamp_nonneg ..)]
    have hs : |W.decomposedScore j (Pieces.arithmeticType n)| ≤ D := by
      cases he : (w.termAt j).slot with
      | left =>
        have hz' : roughRamp .left (w.exponent : ℝ) X n ≠ 0 := by simpa only [R, s, he] using hz
        have h := (score_value_bounds (g := w.leftGrid) (J := W.mesh) ht hX hz'
          (clipped_score_bound (ε := W.leftShift) (W.left_bound j).1)).1
        exact (by simpa only [ClippedWitness.decomposedScore, he] using (h.trans
          ((le_add_of_nonneg_right (hr j)).trans (hPair j))))
      | right =>
        have hz' : roughRamp .right (w.exponent : ℝ) X n ≠ 0 := by simpa only [R, s, he] using hz
        have h := (score_value_bounds (g := w.rightGrid) (J := W.mesh) ht hX hz'
          (clipped_score_bound (ε := W.rightShift) (W.right_bound j).1)).1
        exact (by simpa only [ClippedWitness.decomposedScore, he] using (h.trans
          ((le_add_of_nonneg_left (hl j)).trans (hPair j))))
    calc
      _ ≤ logScale X * D := mul_le_mul ((roughRamp_le_log s _ _ _).trans hLog) hs (abs_nonneg _) hL
      _ = _ := mul_comm _ _

/-- A genuine prime pair pays at most the absolute tensor budget times the
square of the logarithm. Neither marked-box guard is active at the prime atom. -/
theorem ClippedWitness.physicalKernel_prime_le {w : Witness} {μ : ℝ} (W : ClippedWitness w μ)
    (ρ : w.GuardedIndex → DSWeight) (X : ℕ) {n m : ℕ} (hn : n.Prime) (hm : m.Prime) :
    W.physicalKernel ρ X n m ≤
      tensorBudget (fun i => (w.termAt i).coefficient) W.leftBound W.rightBound * Real.log X ^ 2 := by
  let A := tensorBudget (fun i => (w.termAt i).coefficient) W.leftBound W.rightBound
  let wL := roughRamp .left (w.exponent : ℝ) X n
  let wR := roughRamp .right (w.exponent : ℝ) X m
  let T := ∑ i, (w.termAt i).coefficient * (leftValue W X n i * rightValue W X m i)
  have hL (i : w.Index) : |leftValue W X n i| ≤ W.leftBound i := by
    rw [leftValue_prime W X n hn i]
    exact (W.left_bound i).2.1
  have hR (i : w.Index) : |rightValue W X m i| ≤ W.rightBound i := by
    rw [rightValue_prime W X m hm i]
    exact (W.right_bound i).2.1
  have hT : |T| ≤ A := tensor_abs_le_budget _ _ _ _ _ hL hR
  have hA := (abs_nonneg T).trans hT
  have hL₀ : 0 ≤ wL := roughRamp_nonneg ..
  have hR₀ : 0 ≤ wR := roughRamp_nonneg ..
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  rw [physicalKernel_factor]
  simp only [arithmeticBoundary, if_pos hn, if_pos hm, Bool.false_eq_true, if_false, add_zero, mul_zero, sub_zero]
  change wL * wR * T ≤ A * Real.log (X : ℝ) ^ 2
  calc
    _ ≤ wL * wR * A := mul_le_mul_of_nonneg_left ((le_abs_self T).trans hT) (mul_nonneg hL₀ hR₀)
    _ ≤ (Real.log (X : ℝ) * Real.log (X : ℝ)) * A := mul_le_mul_of_nonneg_right
      (mul_le_mul (roughRamp_le_log .left _ _ _) (roughRamp_le_log .right _ _ _) hR₀ hlog) hA
    _ = _ := by ring

/-- Every non-prime pair has nonpositive signed physical weight, including
when only one of its two coordinates lies in a marked fine box. -/
theorem ClippedWitness.physicalKernel_nonpos {w : Witness} {μ : ℝ} (hc : Certificate w)
    (W : ClippedWitness w μ) (ρ : w.GuardedIndex → DSWeight) :
    ∀ᶠ X : ℕ in atTop, ∀ n m : ℕ, ¬ (n.Prime ∧ m.Prime) → W.physicalKernel ρ X n m ≤ 0 := by
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := Rat.cast_lt.mpr hc.range.1
    norm_num at h ⊢
    exact h
  have ht₀ : 0 < (w.exponent : ℝ) := by linarith
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((2 : ℝ) * W.mesh)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hLog] with X hX hlog
  intro n m hOff
  rw [physicalKernel_factor]
  by_cases hn : roughRamp .left (w.exponent : ℝ) X n = 0
  · simp [hn]
  by_cases hm : roughRamp .right (w.exponent : ℝ) X m = 0
  · simp [hm]
  have hLC := arithmeticCell_contains hc.leftGrid ht₀ W.mesh_pos hX hlog hn
  have hRC := arithmeticCell_contains hc.rightGrid ht₀ W.mesh_pos hX hlog hm
  have hLeft (i : w.Index) : |leftValue W X n i| ≤ W.leftBound i := by
    cases hs : (w.termAt i).slot with
    | left =>
      simpa only [leftValue, ClippedWitness.decomposedScore, hs] using
        (score_value_bounds (g := w.leftGrid) (J := W.mesh) ht hX hn
          (clipped_score_bound (ε := W.leftShift) (W.left_bound i).1)).1
    | right =>
      have hB : ScoreBound (w.termAt i).left (W.leftBound i) :=
        ⟨(W.left_bound i).1.1, (W.left_bound i).2⟩
      simpa only [leftValue, hs] using (score_value_bounds (g := w.leftGrid) (J := W.mesh) ht hX hn hB).2
  have hRight (i : w.Index) : |rightValue W X m i| ≤ W.rightBound i := by
    cases hs : (w.termAt i).slot with
    | left =>
      have hB : ScoreBound (w.termAt i).right (W.rightBound i) :=
        ⟨(W.right_bound i).1.1, (W.right_bound i).2⟩
      simpa only [rightValue, hs] using (score_value_bounds (g := w.rightGrid) (J := W.mesh) ht hX hm hB).2
    | right =>
      simpa only [rightValue, ClippedWitness.decomposedScore, hs] using
        (score_value_bounds (g := w.rightGrid) (J := W.mesh) ht hX hm
          (clipped_score_bound (ε := W.rightShift) (W.right_bound i).1)).1
  apply guarded_tensor_nonpos _ W.leftBound W.rightBound _ _ hLeft hRight _ _
    (roughRamp_nonneg ..) (roughRamp_nonneg ..)
  intro hLM hRM
  have hDegree {s : Slot} {q : ℕ} (hq : roughRamp s (w.exponent : ℝ) X q ≠ 0) :
      q.primeFactorsList.length ≤ 7 := by
    obtain ⟨hSlot, hq₁, _, hRough⟩ := roughRamp_support hq
    have hY := (support_bounds s hSlot).2.trans (show X ≤ Y X by unfold Y; omega)
    exact DS5Pieces.rough_length_le_seven hX (by omega : 0 < q) hY ht hRough
  have hReal (i : w.Index) : TermRealizable w.leftGrid w.rightGrid (w.termAt i) :=
    witness_terms_realizable hc _ (List.get_mem _ _)
  have hLValue (i : w.Index) : leftValue W X n i = (w.termAt i).left (Pieces.arithmeticType n) := by
    cases hs : (w.termAt i).slot with
    | left =>
      have hTable : (w.termAt i).left = (W.table i).score w.leftGrid := W.left_table i (by
        change (match (w.termAt i).slot with | .left => true | .right => false) = true
        simp [hs])
      rw [hTable]
      simpa only [leftValue, ClippedWitness.decomposedScore, hs] using
        clippedScore_arithmetic_interior W.left_agreement (hDegree hn) hLC hLM (W.table i)
    | right =>
      simpa only [leftValue, hs] using boxScore_eq_of_interior (hReal i).left hLC hLM
  have hRValue (i : w.Index) : rightValue W X m i = (w.termAt i).right (Pieces.arithmeticType m) := by
    cases hs : (w.termAt i).slot with
    | left =>
      simpa only [rightValue, hs] using boxScore_eq_of_interior (hReal i).right hRC hRM
    | right =>
      have hTable : (w.termAt i).right = (W.table i).score w.rightGrid := W.right_table i (by
        change (!(match (w.termAt i).slot with | .left => true | .right => false)) = true
        simp [hs])
      rw [hTable]
      simpa only [rightValue, ClippedWitness.decomposedScore, hs] using
        clippedScore_arithmetic_interior W.right_agreement (hDegree hm) hRC hRM (W.table i)
  simp_rw [hLValue, hRValue]
  rw [sum_terms w (fun e ↦ e.coefficient * (e.left (Pieces.arithmeticType n) * e.right (Pieces.arithmeticType m)))]
  have hOpen {s : Slot} {g : Grid} {q : ℕ} (hg : g.Valid w.exponent)
      (hq : roughRamp s (w.exponent : ℝ) X q ≠ 0) : g.openType (Pieces.arithmeticType q) := by
    obtain ⟨h, hq₁, hSF, hRough⟩ := roughRamp_support hq
    exact arithmeticType_open hg ht₀ hq₁ ((support_bounds s h).2.trans (by unfold Y; omega)) hSF hRough
  exact ds6_certificate_comparison hc (hOpen hc.leftGrid hn) (hOpen hc.rightGrid hm)
    (fun h ↦ hOff ⟨(arithmeticType_prime_iff _).mp h.1, (arithmeticType_prime_iff _).mp h.2⟩)

#print axioms ClippedWitness.physicalKernel_nonpos
#print axioms ClippedWitness.physicalKernel_prime_le
#print axioms ClippedWitness.decomposed_zero_gt
#print axioms ClippedWitness.exists_decomposed_abs_bound

end

end GoldbachT12.B1
