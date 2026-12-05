import GoldbachB1.LogBranchWindows

/-! Affine log windows for marked-divisor products and the order of their primes. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def productRatioLogWindow {k : ℕ} (S : Finset (Fin k)) (boundary : ℝ) (lower strict : Bool) :
    BranchLogForm k where
  output := if lower then boundary else -boundary
  factor j := if j ∈ S then (if lower then -1 else 1) else 0
  intercept := 0
  strict := strict

theorem productRatioLogWindow_holds {k n : ℕ} (hn : 1 < n) (S : Finset (Fin k))
    (boundary : ℝ) (lower strict : Bool) (v : Fin k → ℕ) (hv : ∀ j ∈ S, 0 < v j) :
    (productRatioLogWindow S boundary lower strict).Holds n v ↔
      let r := Real.log (↑(∏ j ∈ S, v j) : ℝ) / Real.log n
      if lower then (if strict then boundary < r else boundary ≤ r)
        else (if strict then r < boundary else r ≤ boundary) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hsum (c : ℝ) : (∑ j : Fin k, (if j ∈ S then c else 0) * Real.log (v j)) =
      c * Real.log (↑(∏ j ∈ S, v j) : ℝ) := by
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, Nat.cast_prod, Real.log_prod, mul_sum]
    exact fun j hj ↦ Nat.cast_ne_zero.mpr (hv j hj).ne'
  cases lower <;> cases strict <;>
    simp only [productRatioLogWindow, BranchLogForm.Holds, Bool.false_eq_true, if_false,
      Bool.true_eq, if_true, BranchLogForm.value, hsum, one_mul, neg_one_mul, add_zero,
      div_le_iff₀ hlog, div_lt_iff₀ hlog, le_div_iff₀ hlog, lt_div_iff₀ hlog] <;>
    constructor <;> intro h <;> linarith only [h]

def factorOrderLogWindow {k : ℕ} (i j : Fin k) : BranchLogForm k where
  output := 0
  factor p := (if p = i then 1 else 0) - (if p = j then 1 else 0)
  intercept := 0
  strict := false

theorem factorOrderLogWindow_holds {k n : ℕ} (v : Fin k → ℕ) (i j : Fin k)
    (hi : 0 < v i) (hj : 0 < v j) : (factorOrderLogWindow i j).Holds n v ↔ v i ≤ v j := by
  unfold BranchLogForm.Holds BranchLogForm.value factorOrderLogWindow
  simp only [Bool.false_eq_true, if_false, zero_mul, zero_add, add_zero, sub_mul, sum_sub_distrib,
    ite_mul, one_mul, sum_ite_eq', mem_univ, if_true, sub_nonpos, Real.log_le_log_iff
      (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj), Nat.cast_le]

def orderedTailWindows (k : ℕ) : Finset (BranchLogForm (k + 1)) :=
  ((univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2).image
    fun p ↦ factorOrderLogWindow p.1.succ p.2.succ

theorem orderedTailWindows_holds {k n : ℕ} (v : Fin (k + 1) → ℕ) (hv : ∀ j, 0 < v j) :
    (∀ g ∈ orderedTailWindows k, g.Holds n v) ↔ Monotone (Fin.tail v) := by
  rw [monotone_iff_forall_lt]
  constructor
  · intro h i j hij
    exact (factorOrderLogWindow_holds v i.succ j.succ (hv _) (hv _)).mp
      (h _ (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩))
  · intro h g hg
    obtain ⟨⟨i, j⟩, hmem, rfl⟩ := mem_image.mp hg
    exact (factorOrderLogWindow_holds v i.succ j.succ (hv _) (hv _)).mpr (h (mem_filter.mp hmem).2)

#print axioms productRatioLogWindow_holds
#print axioms orderedTailWindows_holds

end

end GoldbachT12.B1
