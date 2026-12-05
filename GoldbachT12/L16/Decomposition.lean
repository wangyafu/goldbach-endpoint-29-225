import GoldbachT12.L16.LabelledStopping
import GoldbachT12.L16.L2Error

/-! Exact finite-circle decomposition of a labelled rough weight into its stopped and free parts. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

variable {d : ℕ}

def finiteTransform (X : ℕ) (w : ℕ → ℂ) (α : Torus) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 X, w n * phase (n : ℤ) α

def roughPart (z : ℝ) (b : ℕ) (slot : ℕ → Fin d) (c : ℕ → (Fin d → ℕ) → ℂ)
    (n : ℕ) : ℂ :=
  ∑ v ∈ factorLabels d n, c n v * ∏ i ∈ Finset.range b, (roughIndicator z (v (slot i)) : ℂ)

def freePart (z : ℝ) (K b : ℕ) (slot : ℕ → Fin d) (c : ℕ → (Fin d → ℕ) → ℂ)
    (n : ℕ) : ℂ :=
  ∑ v ∈ factorLabels d n, c n v * ∏ i ∈ Finset.range b, (truncatedSieve z K (v (slot i)) : ℂ)

def neighborProduct (z Z : ℝ) (b i : ℕ) (v : ℕ → ℕ) : ℂ :=
  (∏ j ∈ Finset.range i, (roughIndicator z (v j) : ℂ)) *
    (∏ j ∈ Finset.Ico (i+1) b, (roughIndicator Z (v j) : ℂ))

def stoppedSlotTransform (X b i : ℕ) (z Z : ℝ) (slot : ℕ → Fin d)
    (c : ℕ → (Fin d → ℕ) → ℂ) (α : Torus) : ℂ :=
  ∑ p ∈ eligiblePrimes X z Z, ∑ u ∈ Finset.Ioc 0 (X/p), ∑ w ∈ factorLabels d u,
    c (p*u) (restoreFactor (slot i) p w) * (roughIndicator p (w (slot i)) : ℂ) *
      neighborProduct z Z b i (fun j ↦ restoreFactor (slot i) p w (slot j)) *
      phase ((p*u : ℕ) : ℤ) α

private theorem roughPart_pointwise (z Z : ℝ) (hzZ : z ≤ Z) (b : ℕ) (slot : ℕ → Fin d)
    (c : ℕ → (Fin d → ℕ) → ℂ) (n : ℕ) :
    roughPart Z b slot c n = roughPart z b slot c n - ∑ i ∈ Finset.range b,
      ∑ v ∈ factorLabels d n, c n v * (stoppingSum z Z (v (slot i)) : ℂ) *
        neighborProduct z Z b i (fun j ↦ v (slot j)) := by
  have h (v : Fin d → ℕ) : (∏ i ∈ Finset.range b, (roughIndicator Z (v (slot i)) : ℂ)) =
      (∏ i ∈ Finset.range b, (roughIndicator z (v (slot i)) : ℂ)) - ∑ i ∈ Finset.range b,
        (stoppingSum z Z (v (slot i)) : ℂ) * neighborProduct z Z b i (fun j ↦ v (slot j)) := by
    have hcast := congrArg (fun t : ℤ ↦ (t : ℂ)) (rough_product_stopping hzZ (fun j ↦ v (slot j)) b)
    simpa only [neighborProduct, Int.cast_prod, Int.cast_sub, Int.cast_sum, Int.cast_mul, mul_assoc] using hcast
  simp only [roughPart, h, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := factorLabels d n)]

theorem roughPart_stopping_decomposition (X b : ℕ) {z Z : ℝ} (hzZ : z ≤ Z) (slot : ℕ → Fin d)
    (c : ℕ → (Fin d → ℕ) → ℂ) (α : Torus) :
    finiteTransform X (roughPart Z b slot c) α =
      finiteTransform X (roughPart z b slot c) α -
        ∑ i ∈ Finset.range b, stoppedSlotTransform X b i z Z slot c α := by
  simp only [finiteTransform, roughPart_pointwise z Z hzZ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := Finset.Ioc 0 X) (t := Finset.range b)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := reindex_stopped_sum z Z (slot i) (X := X) (fun n v p ↦
    c n v * (roughIndicator p (v (slot i)/p) : ℂ) * neighborProduct z Z b i (fun j ↦ v (slot j)) *
      phase (n : ℤ) α)
  simp only [stoppingSum, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine h.trans ?_
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hpos := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  simp only [restoreFactor, Function.update_self, Nat.mul_div_cancel_left _ hpos]

theorem original_weight_decomposition (X K b : ℕ) {z Z : ℝ} (hzZ : z ≤ Z) (slot : ℕ → Fin d)
    (c : ℕ → (Fin d → ℕ) → ℂ) (α : Torus) :
    finiteTransform X (fun n ↦ if Squarefree n then roughPart Z b slot c n else 0) α =
      finiteTransform X (freePart z K b slot c) α - ∑ i ∈ Finset.range b, stoppedSlotTransform X b i z Z slot c α -
      finiteTransform X (fun n ↦ (freePart z K b slot c n - roughPart z b slot c n) +
        if Squarefree n then 0 else roughPart Z b slot c n) α := by
  classical
  have h (n : ℕ) : (if Squarefree n then roughPart Z b slot c n else (0:ℂ)) =
      roughPart Z b slot c n - (if Squarefree n then 0 else roughPart Z b slot c n) := by
    split <;> simp_all
  conv_lhs => simp only [h, finiteTransform, sub_mul, Finset.sum_sub_distrib]
  rw [← finiteTransform, roughPart_stopping_decomposition X b hzZ]
  simp only [finiteTransform, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

#print axioms roughPart_stopping_decomposition
#print axioms original_weight_decomposition

end
end GoldbachT12.L16
