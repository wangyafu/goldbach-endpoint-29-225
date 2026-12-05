import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! A single inward cutoff works on every unmarked box of a fixed mesh. -/

open Finset Set

namespace GoldbachT12.B1

/-- A finite family of continuous functions without zeros on their respective
compact sets has a common positive lower bound in absolute value. -/
theorem exists_uniform_wall_separation {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ i, TopologicalSpace (U i)] (box : ∀ i, Set (U i))
    (wall : ∀ i, U i → ℝ) (hbox : ∀ i, IsCompact (box i))
    (hwall : ∀ i, Continuous (wall i)) (hzero : ∀ i x, x ∈ box i → wall i x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i x, x ∈ box i → ε ≤ |wall i x| := by
  classical
  have hone (i : ι) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ box i, r ≤ |wall i x| := by
    by_cases hn : (box i).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (hbox i).exists_isMinOn hn (hwall i).abs.continuousOn
      exact ⟨|wall i x|, abs_pos.mpr (hzero i x hx), fun y hy ↦ hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
  choose r hr hb using hone
  let values : Finset ℝ := insert 1 (Finset.univ.image r)
  have hn : values.Nonempty := insert_nonempty _ _
  let ε := values.min' hn
  have he : ε ∈ values := min'_mem _ _
  refine ⟨ε, ?_, fun i x hx ↦ ?_⟩
  · rcases mem_insert.mp he with h | h
    · exact h.symm ▸ zero_lt_one
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact hi ▸ hr i
  · exact (min'_le values (r i) (mem_insert_of_mem (mem_image_of_mem r (Finset.mem_univ i)))).trans
      (hb i x hx)

#print axioms exists_uniform_wall_separation

/-- A common separation may be chosen as a reciprocal integer. The resulting
cutoffs can be represented on an integer refinement of the original grid. -/
theorem exists_inverse_nat_below {r : ℝ} (hr : 0 < r) :
    ∃ M : ℕ, 0 < M ∧ 0 < (1 : ℝ) / M ∧ (1 : ℝ) / M < r := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  have hMr : (0 : ℝ) < M := (one_div_pos.mpr hr).trans hM
  have h : 1 < (M : ℝ) * r := (div_lt_iff₀ hr).mp hM
  exact ⟨M, Nat.cast_pos.mp hMr, one_div_pos.mpr hMr, (div_lt_iff₀ hMr).mpr (by simpa [mul_comm] using h)⟩

#print axioms exists_inverse_nat_below

/-- Moving a cutoff from `b` to `b - 1/M` is exactly a unit step on the
mesh with denominator multiplied by `M`. -/
theorem scaled_cutoff_lt_iff {M b : ℕ} (hM : 0 < M) (hb : 0 < b) (u : ℝ) :
    ((M : ℝ) * u < ((b * M - 1 : ℕ) : ℝ)) ↔ u < (b : ℝ) - 1 / (M : ℝ) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbm : 1 ≤ b * M := Nat.mul_pos hb hM
  rw [Nat.cast_sub hbm, Nat.cast_mul, Nat.cast_one]
  have hCut : (M : ℝ) * ((b : ℝ) - 1 / (M : ℝ)) = (b : ℝ) * (M : ℝ) - 1 := by
    rw [mul_sub, mul_one_div_cancel hMr.ne', mul_comm (M : ℝ) (b : ℝ)]
  rw [← hCut]
  exact mul_lt_mul_iff_of_pos_left hMr

#print axioms scaled_cutoff_lt_iff

/-- Scaling the denominator and every knot by the same positive integer
preserves all original bin labels. -/
theorem scaled_knot_count {M : ℕ} (hM : 0 < M) (denom : ℕ) (knots : List ℕ) (u : ℝ) :
    ((knots.map (fun b => b * M)).filter
      (fun b : ℕ => decide ((b : ℝ) ≤ ((denom * M : ℕ) : ℝ) * u))).length =
      (knots.filter (fun b : ℕ => decide ((b : ℝ) ≤ (denom : ℝ) * u))).length := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTest (b : ℕ) :
      (decide (((b * M : ℕ) : ℝ) ≤ ((denom * M : ℕ) : ℝ) * u)) =
        decide ((b : ℝ) ≤ (denom : ℝ) * u) := by
    apply decide_eq_decide.mpr
    rw [Nat.cast_mul, Nat.cast_mul, mul_comm (b : ℝ), mul_assoc, mul_left_comm (denom : ℝ)]
    exact mul_le_mul_iff_of_pos_left hMr
  have hPredicate : (fun b : ℕ => decide ((b : ℝ) ≤ ((denom * M : ℕ) : ℝ) * u)) ∘ (fun b => b * M) =
      (fun b : ℕ => decide ((b : ℝ) ≤ (denom : ℝ) * u)) := funext hTest
  rw [List.filter_map, List.length_map, hPredicate]

#print axioms scaled_knot_count

/-- The two clipped DS6 cutoffs allow a common set-spectrum exponent below
the endpoint, with reserves for the prefix dilations and threshold losses. -/
theorem ds6_clipped_exponents {ε : ℝ} (hε : 0 < ε) :
    ∃ a σ r s : ℝ,
      1 / 8 < a ∧ a + 2 * s < 29 / 225 ∧ a < 1 / 6 ∧
      0 < r ∧ r < 1 / 400 ∧ 2000 * r ≤ a ∧ 2000 * r ≤ σ ∧ 2 * r ≤ 1 / 120 ∧
      0 < s ∧ 2 * s < r / 4 ∧ s < 3 * r / 4 ∧
      (2032 - ε) / 3600 + 4 * r < (1 + a) / 2 ∧
      (566 - ε) / 3600 + 4 * r < 1 / 8 + a / 4 - σ := by
  let t : ℝ := 29 / 225
  let δ := min (ε / 3600) (t - 1 / 8) / 8
  have hδ : 0 < δ := div_pos (lt_min (by positivity) (by norm_num [t])) (by norm_num)
  have hδε : 8 * δ ≤ ε / 3600 := by
    dsimp only [δ]
    linarith only [min_le_left (ε / 3600) (t - 1 / 8)]
  have hδt : 8 * δ ≤ t - 1 / 8 := by
    dsimp only [δ]
    linarith only [min_le_right (ε / 3600) (t - 1 / 8)]
  let a := t - δ
  let r := min δ (1 / 120) / 4000
  have hr : 0 < r := div_pos (lt_min hδ (by norm_num)) (by norm_num)
  have hrδ : 4000 * r ≤ δ := by
    dsimp only [r]
    linarith only [min_le_left δ (1 / 120 : ℝ)]
  have hrρ : 4000 * r ≤ 1 / 120 := by
    dsimp only [r]
    linarith only [min_le_right δ (1 / 120 : ℝ)]
  let s := min δ r / 16
  have hs : 0 < s := div_pos (lt_min hδ hr) (by norm_num)
  have hsδ : 16 * s ≤ δ := by
    dsimp only [s]
    linarith only [min_le_left δ r]
  have hsr : 16 * s ≤ r := by
    dsimp only [s]
    linarith only [min_le_right δ r]
  refine ⟨a, δ, r, s, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, hs, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [a, t] at * <;> linarith

#print axioms ds6_clipped_exponents

end GoldbachT12.B1
