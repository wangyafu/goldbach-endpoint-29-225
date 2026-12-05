import GoldbachT12.Comparison.ArchivedPrice

/-! A finite, signed stage price proved from separate moment intervals. -/

open scoped BigOperators

namespace GoldbachT12.T12

noncomputable section

variable {α : Type*} [Fintype α]

def moment (w f : α → ℝ) : ℝ := ∑ x, w x*f x

theorem pairMean_separable (w f g : α → ℝ) :
    pairMean w (fun x y ↦ f x*g y) = moment w f * moment w g := by
  unfold pairMean moment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

def momentLo (lo hi f : α → ℝ) : ℝ := ∑ x, min (lo x*f x) (hi x*f x)

def momentHi (lo hi f : α → ℝ) : ℝ := ∑ x, max (lo x*f x) (hi x*f x)

theorem moment_mem_interval (lo hi w f : α → ℝ) (hl : ∀ x, lo x ≤ w x) (hh : ∀ x, w x ≤ hi x) :
    momentLo lo hi f ≤ moment w f ∧ moment w f ≤ momentHi lo hi f := by
  have hterm (x : α) : min (lo x*f x) (hi x*f x) ≤ w x*f x ∧ w x*f x ≤ max (lo x*f x) (hi x*f x) := by
    rcases le_total 0 (f x) with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right (hl x) h),
        (mul_le_mul_of_nonneg_right (hh x) h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right (hh x) h),
        (mul_le_mul_of_nonpos_right (hl x) h).trans (le_max_left _ _)⟩
  exact ⟨Finset.sum_le_sum fun x _ ↦ (hterm x).1, Finset.sum_le_sum fun x _ ↦ (hterm x).2⟩

def productHi (a b c d : ℝ) : ℝ := max (max (a*c) (a*d)) (max (b*c) (b*d))

theorem mul_le_productHi {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x*y ≤ productHi a b c d := by
  unfold productHi
  rcases le_total 0 y with h | h
  · refine (mul_le_mul_of_nonneg_right hx.2 h).trans ((?_ : b*y ≤ max (b*c) (b*d)).trans (le_max_right _ _))
    rcases le_total 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_left hy.2 hb).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 hb).trans (le_max_left _ _)
  · refine (mul_le_mul_of_nonpos_right hx.1 h).trans ((?_ : a*y ≤ max (a*c) (a*d)).trans (le_max_left _ _))
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)

private def subtractedStage (P : α → ℝ) (D : ℕ → α → ℝ) (j : ℕ) (x y : α) : ℝ :=
  if j%2 = 0 then residual P D x (j+1)*D (j+2) y else D (j+2) x*residual P D y (j+1)

omit [Fintype α] in
private theorem partialKernel_stageSum (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α) (n : ℕ) :
    partialKernel P D x y n = D 1 x*P y - ∑ j ∈ Finset.range n, subtractedStage P D j x y := by
  induction n with
  | zero => simp [partialKernel]
  | succ n ih => rw [partialKernel, Finset.sum_range_succ, ih, subtractedStage, sub_sub]

private theorem subtractedStage_mean (w P : α → ℝ) (D : ℕ → α → ℝ) (j : ℕ) :
    pairMean w (subtractedStage P D j) =
      moment w (fun x ↦ residual P D x (j+1))*moment w (D (j+2)) := by
  by_cases hj : j%2 = 0
  · have he : subtractedStage P D j = fun x y ↦ residual P D x (j+1)*D (j+2) y := by
      funext x y; simp only [subtractedStage,if_pos hj]
    exact he ▸ pairMean_separable w (fun x ↦ residual P D x (j+1)) (D (j+2))
  · have he : subtractedStage P D j = fun x y ↦ D (j+2) x*residual P D y (j+1) := by
      funext x y; simp only [subtractedStage,if_neg hj]
    rw [he,pairMean_separable,mul_comm]

theorem uncorrectedKernel_mean_factor (w P : α → ℝ) (D : ℕ → α → ℝ) :
    pairMean w (uncorrectedKernel P D) = moment w (D 1)*moment w P -
      ∑ j ∈ Finset.range 6, moment w (fun x ↦ residual P D x (j+1))*moment w (D (j+2)) := by
  have he : uncorrectedKernel P D = fun x y ↦ D 1 x*P y -
      ∑ j ∈ Finset.range 6, subtractedStage P D j x y := by
    funext x y
    exact partialKernel_stageSum P D x y 6
  rw [he,pairMean_sub,pairMean_separable,pairMean_sum]
  simp only [subtractedStage_mean]

/-- Bounds on the signed stage moments and the first six residual moments. -/
structure StageMomentIntervals where
  scoreLo : ℕ → ℝ
  scoreHi : ℕ → ℝ
  residualLo : ℕ → ℝ
  residualHi : ℕ → ℝ

def StageMomentIntervals.outward (I : StageMomentIntervals) : ℝ :=
  I.scoreLo 1 - ∑ j ∈ Finset.range 6,
    productHi (I.residualLo (j+1)) (I.residualHi (j+1)) (I.scoreLo (j+2)) (I.scoreHi (j+2))

theorem uncorrectedKernel_mean_ge_outward (w P : α → ℝ) (D : ℕ → α → ℝ) (I : StageMomentIntervals)
    (hP : moment w P = 1) (h₁ : I.scoreLo 1 ≤ moment w (D 1))
    (hd : ∀ j < 6, I.scoreLo (j+2) ≤ moment w (D (j+2)) ∧ moment w (D (j+2)) ≤ I.scoreHi (j+2))
    (hr : ∀ j < 6, I.residualLo (j+1) ≤ moment w (fun x ↦ residual P D x (j+1)) ∧
      moment w (fun x ↦ residual P D x (j+1)) ≤ I.residualHi (j+1)) :
    I.outward ≤ pairMean w (uncorrectedKernel P D) := by
  rw [uncorrectedKernel_mean_factor, hP, mul_one]
  apply sub_le_sub h₁
  exact Finset.sum_le_sum fun j hj ↦ mul_le_productHi (hr j (Finset.mem_range.mp hj)) (hd j (Finset.mem_range.mp hj))

#print axioms pairMean_separable
#print axioms moment_mem_interval
#print axioms mul_le_productHi
#print axioms uncorrectedKernel_mean_factor
#print axioms uncorrectedKernel_mean_ge_outward

end
end GoldbachT12.T12
