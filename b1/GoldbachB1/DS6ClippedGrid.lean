import GoldbachB1.CutoffSeparation
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6PiecesColumns

/-! The inward shifts on the compact certificate as an exact integer grid. -/

open Goldbach.DS6

namespace GoldbachT12.B1

def compactClippedGrid (M : ℕ) : Grid :=
  ⟨3600 * M, 464 * M, 2032 * M - 1, 566 * M - 1,
    [464 * M, 566 * M - 1, 566 * M, 928 * M, 1104 * M, 1466 * M, 1800 * M, 1916 * M],
    [1104 * M, 1568 * M, 1800 * M, 2032 * M - 1, 2032 * M],
    [1104 * M, 1568 * M, 1800 * M],
    [1104 * M, 1568 * M, 1800 * M, 2032 * M]⟩

theorem compactClippedGrid_valid {M : ℕ} (hM : 0 < M) :
    (compactClippedGrid M).Valid (29 / 225) := by
  have hMr : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  have hD : (0 : ℚ) < ((3600 * M : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDiv (b : ℕ) : (((b * M : ℕ) : ℚ) / ((3600 * M : ℕ) : ℚ)) = (b : ℚ) / 3600 := by
    push_cast
    field_simp [hMr.ne'] <;> ring
  have hCut (b : ℕ) : (((b * M - 1 : ℕ) : ℚ) / ((3600 * M : ℕ) : ℚ)) ≤ (b : ℚ) / 3600 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hD.le).trans_eq (hDiv b)
  constructor
  · change 0 < 3600 * M
    omega
  · change (((464 * M : ℕ) : ℚ) / ((3600 * M : ℕ) : ℚ)) = 29 / 225
    rw [hDiv 464]
    norm_num
  · exact (hCut 2032).trans_eq (by norm_num)
  · exact (hCut 566).trans_eq (by norm_num)
  · simp [compactClippedGrid, List.pairwise_cons] <;> omega
  · simp [compactClippedGrid, List.pairwise_cons] <;> omega
  · simp [compactClippedGrid, List.pairwise_cons] <;> omega
  · simp [compactClippedGrid, List.pairwise_cons] <;> omega
  · rfl
  · intro b hb
    simp [compactClippedGrid] at hb ⊢ <;> omega
  · simp [compactClippedGrid]
  · right
    simp [compactClippedGrid]
  · intro b hb
    simp [compactClippedGrid] at hb ⊢ <;> omega
  · intro b hb
    simp [compactClippedGrid] at hb ⊢ <;> omega

theorem compactClippedGrid_typeI {M : ℕ} (hM : 0 < M) (u : ℝ) :
    ((compactClippedGrid M).denominator * u < ((compactClippedGrid M).typeILimit : ℝ)) ↔
      (Goldbach.DS6.Finite.compactGrid.denominator : ℝ) * u <
        (Goldbach.DS6.Finite.compactGrid.typeILimit : ℝ) - 1 / (M : ℝ) := by
  change (((3600 * M : ℕ) : ℝ) * u < ((2032 * M - 1 : ℕ) : ℝ)) ↔
    (3600 : ℝ) * u < 2032 - 1 / (M : ℝ)
  rw [Nat.cast_mul, mul_assoc, mul_left_comm]
  exact scaled_cutoff_lt_iff (b := 2032) hM (by omega) _

theorem compactClippedGrid_short {M : ℕ} (hM : 0 < M) (u : ℝ) :
    ((compactClippedGrid M).denominator * u < ((compactClippedGrid M).shortLimit : ℝ)) ↔
      (Goldbach.DS6.Finite.compactGrid.denominator : ℝ) * u <
        (Goldbach.DS6.Finite.compactGrid.shortLimit : ℝ) - 1 / (M : ℝ) := by
  change (((3600 * M : ℕ) : ℝ) * u < ((566 * M - 1 : ℕ) : ℝ)) ↔
    (3600 : ℝ) * u < 566 - 1 / (M : ℝ)
  rw [Nat.cast_mul, mul_assoc, mul_left_comm]
  exact scaled_cutoff_lt_iff (b := 566) hM (by omega) _

/-- Both analytic cutoffs have an explicit positive margin on the selected grid. -/
theorem compactClippedGrid_endpoint_cutoffs {M : ℕ} (hM : 0 < M) :
    ((compactClippedGrid M).typeILimit : ℝ) / (compactClippedGrid M).denominator =
        (1 + 29 / 225) / 2 - 1 / (3600 * (M : ℝ)) ∧
    ((compactClippedGrid M).shortLimit : ℝ) / (compactClippedGrid M).denominator =
        1 / 8 + (29 / 225) / 4 - 1 / (3600 * (M : ℝ)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcoord (c : ℕ) (hc : 1 ≤ c * M) :
      ((c * M - 1 : ℕ) : ℝ) / ((3600 * M : ℕ) : ℝ) = (c : ℝ) / 3600 - 1 / (3600 * (M : ℝ)) := by
    rw [Nat.cast_sub hc]
    push_cast
    field_simp [hMr.ne'] <;> ring
  constructor
  · change ((2032 * M - 1 : ℕ) : ℝ) / ((3600 * M : ℕ) : ℝ) = _
    rw [hcoord 2032 (by omega)]
    norm_num
  · change ((566 * M - 1 : ℕ) : ℝ) / ((3600 * M : ℕ) : ℝ) = _
    rw [hcoord 566 (by omega)]
    norm_num

theorem compactClippedGrid_aggregateBin {M : ℕ} (hM : 0 < M) (u : ℝ) :
    (compactClippedGrid M).bin (compactClippedGrid M).aggregateKnots u =
      Goldbach.DS6.Finite.compactGrid.bin Goldbach.DS6.Finite.compactGrid.aggregateKnots u := by
  rw [Goldbach.DS6.Pieces.bin_eq_filter, Goldbach.DS6.Pieces.bin_eq_filter]
  exact scaled_knot_count hM 3600 [1104, 1568, 1800] u

theorem compactClippedGrid_sideBin {M : ℕ} (hM : 0 < M) (u : ℝ) :
    (compactClippedGrid M).bin (compactClippedGrid M).sideKnots u =
      Goldbach.DS6.Finite.compactGrid.bin Goldbach.DS6.Finite.compactGrid.sideKnots u := by
  rw [Goldbach.DS6.Pieces.bin_eq_filter, Goldbach.DS6.Pieces.bin_eq_filter]
  exact scaled_knot_count hM 3600 [1104, 1568, 1800, 2032] u

/-- The new prime knot splits the original lowest cell in two. Every original
label is recovered by subtracting one from its refined label. -/
theorem compactClippedGrid_primeCell {M : ℕ} (hM : 0 < M) (u : ℝ) :
    (compactClippedGrid M).primeCell u - 1 = Goldbach.DS6.Finite.compactGrid.primeCell u := by
  let tail := [566 * M, 928 * M, 1104 * M, 1466 * M, 1800 * M, 1916 * M]
  let test (b : ℕ) := decide ((b : ℝ) ≤ ((3600 * M : ℕ) : ℝ) * u)
  let first := 464 * M
  let cut := 566 * M - 1
  have hScaled : ((first :: tail).filter test).length =
      Goldbach.DS6.Finite.compactGrid.bin Goldbach.DS6.Finite.compactGrid.primeKnots u := by
    rw [Goldbach.DS6.Pieces.bin_eq_filter]
    exact scaled_knot_count hM 3600 [464, 566, 928, 1104, 1466, 1800, 1916] u
  have hCount : ((first :: cut :: tail).filter test).length =
      ((first :: tail).filter test).length + (if test cut then 1 else 0) := by
    simp only [← List.countP_eq_length_filter, List.countP_cons]
    omega
  simp only [Grid.primeCell]
  rw [Goldbach.DS6.Pieces.bin_eq_filter (compactClippedGrid M), ← hScaled]
  change ((first :: cut :: tail).filter test).length - 1 - 1 = ((first :: tail).filter test).length - 1
  by_cases hCut : test cut
  · rw [hCount, if_pos hCut]
    omega
  · have hBelow : ((3600 * M : ℕ) : ℝ) * u < (cut : ℝ) := lt_of_not_ge (by simpa [test] using hCut)
    have hTail : tail.filter test = [] := List.filter_eq_nil_iff.mpr fun b hb => by
      have hcb : cut ≤ b := by
        simp [tail] at hb
        dsimp only [cut]
        omega
      have hlt := hBelow.trans_le (Nat.cast_le.mpr hcb)
      simpa [test] using not_le_of_gt hlt
    have hLength : ((first :: tail).filter test).length ≤ 1 := by
      simp only [List.filter_cons, hTail]
      split_ifs <;> simp
    rw [hCount, if_neg hCut]
    omega

#print axioms compactClippedGrid_valid
#print axioms compactClippedGrid_typeI
#print axioms compactClippedGrid_short
#print axioms compactClippedGrid_endpoint_cutoffs
#print axioms compactClippedGrid_aggregateBin
#print axioms compactClippedGrid_sideBin
#print axioms compactClippedGrid_primeCell

end GoldbachT12.B1
