import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingRankRangeAuxWindow

/-! The grid step-window estimate preserves the variance exponent. -/

open Finset Goldbach Goldbach.PowerSavingRankRange

namespace GoldbachT12.B1

noncomputable section

/-- A comb variance with error denominator `X^t` gives the same `X^(-t)`
in the window mass. Here `C` includes the entire variance prefactor. -/
theorem grid_stepWindow_mass_exact {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (hdX : d ≤ X)
    {w C t : ℝ} (hC : 0 ≤ C) (F : ℝ → ℂ)
    (hvar : gridMean (P X) (grid (P X))
        (fun α ↦ F α * negativeBlock (rankWindowLength X d w) ((d : ℝ) * α)) ≤
      C * ((rankWindowLength X d w : ℝ) + (rankWindowLength X d w : ℝ) ^ 2 / (x X ^ t))) :
    gridMean (P X) (srWitness X (grid (P X)) d w) F ≤
      64 * C * (max w ((d : ℝ) / x X) + x X ^ (-t)) := by
  let H := rankWindowLength X d w
  let G := grid (P X)
  let E := srWitness X G d w
  let Z (α : ℝ) := F α * negativeBlock H ((d : ℝ) * α)
  obtain ⟨hH, -, hinv, hsmall⟩ := rankWindowLength_bounds hX hd hdX w
  have hHr : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hpt (k : ℕ) (hk : k ∈ E) : (H : ℝ) ^ 2 * ‖F (α_k X k)‖ ^ 2 ≤ 4 * ‖Z (α_k X k)‖ ^ 2 := by
    have hnear : torusDist ((d : ℝ) * α_k X k) ≤ w := (mem_filter.mp hk).2
    have hblock := negativeBlock_norm_lower H ((d : ℝ) * α_k X k) (by
      by_cases h : H = 1
      · exact Or.inl h
      · exact Or.inr ((mul_le_mul_of_nonneg_left hnear hHr.le).trans (hsmall (by omega))))
    have hmul := mul_le_mul_of_nonneg_left hblock (norm_nonneg (F (α_k X k)))
    have hnorm : (H : ℝ) * ‖F (α_k X k)‖ ≤ 2 * ‖Z (α_k X k)‖ := by
      dsimp only [Z]
      rw [norm_mul]
      linarith only [hmul]
    simpa only [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) hnorm 2
  have hG : gridMean (P X) E Z ≤ gridMean (P X) G Z := by
    unfold gridMean
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)) (Nat.cast_nonneg _)
  have hs : (H : ℝ) ^ 2 * gridMean (P X) E F ≤ 4 * gridMean (P X) E Z := by
    simpa only [gridMean, α_k, ← sum_div, ← mul_div_assoc, mul_sum] using
      (div_le_div_of_nonneg_right (sum_le_sum hpt) (Nat.cast_nonneg (α := ℝ) (P X)))
  have hnorm : gridMean (P X) E F ≤ 4 * C * (1 / (H : ℝ) + x X ^ (-t)) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hHr)
    refine (hs.trans ((mul_le_mul_of_nonneg_left hG (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hvar (by norm_num)))).trans_eq ?_
    rw [Real.rpow_neg hx.le]
    field_simp
    <;> ring
  have hinv' : 1 / (H : ℝ) ≤ 16 * max w ((d : ℝ) / x X) := (div_le_iff₀ hHr).mpr hinv
  have ht : 0 ≤ x X ^ (-t) := Real.rpow_nonneg hx.le _
  calc
    _ ≤ 4 * C * (1 / (H : ℝ) + x X ^ (-t)) := hnorm
    _ ≤ 4 * C * (16 * (max w ((d : ℝ) / x X) + x X ^ (-t))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hinv', ht]) (by positivity)
    _ = _ := by ring

#print axioms grid_stepWindow_mass_exact

end

end GoldbachT12.B1
