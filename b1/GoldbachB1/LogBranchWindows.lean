import GoldbachT12.L16.Branch

/-! Turn the output slices and divisor-ratio tests into affine L16 windows. -/

open Finset

namespace GoldbachT12.B1

open L16

noncomputable section

def outputLogWindow (d : ℕ) (boundary : ℝ) (lower strict : Bool) : BranchLogForm d where
  output := if lower then -1 else 1
  factor := 0
  intercept := if lower then Real.log boundary else -Real.log boundary
  strict := strict

theorem outputLogWindow_holds {d n : ℕ} {boundary : ℝ} (hn : 0 < n) (hb : 0 < boundary)
    (lower strict : Bool) (v : Fin d → ℕ) :
    (outputLogWindow d boundary lower strict).Holds n v ↔
      if lower then (if strict then boundary < (n : ℝ) else boundary ≤ (n : ℝ))
        else (if strict then (n : ℝ) < boundary else (n : ℝ) ≤ boundary) := by
  have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  cases lower <;> cases strict <;>
    simp [outputLogWindow, BranchLogForm.Holds, BranchLogForm.value]
  · rw [← Real.log_le_log_iff hx hb]
  · rw [← Real.log_lt_log_iff hx hb]
  · rw [← Real.log_le_log_iff hb hx]
  · rw [← Real.log_lt_log_iff hb hx]

def ratioLogWindow {d : ℕ} (i : Fin d) (boundary : ℝ) (lower strict : Bool) : BranchLogForm d where
  output := if lower then boundary else -boundary
  factor j := if j = i then (if lower then -1 else 1) else 0
  intercept := 0
  strict := strict

theorem ratioLogWindow_holds {d n : ℕ} (hn : 1 < n) (i : Fin d) (boundary : ℝ)
    (lower strict : Bool) (v : Fin d → ℕ) :
    (ratioLogWindow i boundary lower strict).Holds n v ↔
      if lower then (if strict then boundary < Real.log (v i) / Real.log n
        else boundary ≤ Real.log (v i) / Real.log n)
      else (if strict then Real.log (v i) / Real.log n < boundary
        else Real.log (v i) / Real.log n ≤ boundary) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hsum (c : ℝ) : (∑ j : Fin d, (if j = i then c else 0) * Real.log (v j)) = c * Real.log (v i) := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  cases lower <;> cases strict
  · simp only [ratioLogWindow, BranchLogForm.Holds, Bool.false_eq_true, if_false,
      BranchLogForm.value, hsum, one_mul, add_zero, div_le_iff₀ hlog]
    constructor <;> intro h <;> linarith only [h]
  · simp only [ratioLogWindow, BranchLogForm.Holds, Bool.false_eq_true, if_false,
      Bool.true_eq, if_true, BranchLogForm.value, hsum, one_mul, add_zero, div_lt_iff₀ hlog]
    constructor <;> intro h <;> linarith only [h]
  · simp only [ratioLogWindow, BranchLogForm.Holds, Bool.false_eq_true, if_false,
      Bool.true_eq, if_true, BranchLogForm.value, hsum, neg_one_mul, add_zero, le_div_iff₀ hlog]
    constructor <;> intro h <;> linarith only [h]
  · simp only [ratioLogWindow, BranchLogForm.Holds, Bool.true_eq, if_true,
      BranchLogForm.value, hsum, neg_one_mul, add_zero, lt_div_iff₀ hlog]
    constructor <;> intro h <;> linarith only [h]

#print axioms outputLogWindow_holds
#print axioms ratioLogWindow_holds

end

end GoldbachT12.B1
