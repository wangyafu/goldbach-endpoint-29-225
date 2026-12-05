import GoldbachT12.Comparison.ArchiveSummary

/-! From row-wise mass intervals and integer aggregates to the priced comparison. -/

open scoped BigOperators

namespace GoldbachT12.T12

noncomputable section

variable {α : Type*} [Fintype α]

def scaleArchiveMass (v : ℕ) : ℝ := (v:ℝ)/archiveMassUnit

def massNumeratorLo (lo hi : α → ℕ) (f : α → ℤ) : ℤ :=
  ∑ x, min ((lo x:ℤ)*f x) ((hi x:ℤ)*f x)

def massNumeratorHi (lo hi : α → ℕ) (f : α → ℤ) : ℤ :=
  ∑ x, max ((lo x:ℤ)*f x) ((hi x:ℤ)*f x)

private theorem moment_le_of_integer_bounds (w : α → ℝ) (lo hi : α → ℕ) (f : α → ℤ) {L U : ℤ}
    (hw₁ : ∀ x, scaleArchiveMass (lo x) ≤ w x) (hw₂ : ∀ x, w x ≤ scaleArchiveMass (hi x))
    (hL : L ≤ massNumeratorLo lo hi f) (hU : massNumeratorHi lo hi f ≤ U) :
    (L:ℝ)/(archiveMassUnit*archiveScoreUnit) ≤ moment w (fun x ↦ (f x:ℝ)/archiveScoreUnit) ∧
    moment w (fun x ↦ (f x:ℝ)/archiveScoreUnit) ≤ (U:ℝ)/(archiveMassUnit*archiveScoreUnit) := by
  let d : ℝ := (archiveMassUnit:ℝ)*archiveScoreUnit
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hscale (q : ℕ) (z : ℤ) : scaleArchiveMass q*((z:ℝ)/archiveScoreUnit) = (((q:ℤ)*z:ℤ):ℝ)/d := by
    push_cast
    exact div_mul_div_comm _ _ _ _
  have h := moment_mem_interval _ _ w (fun x ↦ (f x:ℝ)/archiveScoreUnit) hw₁ hw₂
  unfold momentLo momentHi at h
  simp_rw [hscale, min_div_div_right hd, max_div_div_right hd, ← Int.cast_min, ← Int.cast_max] at h
  rw [← Finset.sum_div, ← Int.cast_sum, ← Finset.sum_div, ← Int.cast_sum] at h
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hL) hd).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hU) hd)⟩

def naturalFiberMass {β : Type*} [Fintype β] (w r : β → ℕ) (k : ℕ) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ r x = k), w x

private theorem fiberMass_scaled {β : Type*} [Fintype β] (w r : β → ℕ) (k : ℕ) :
    fiberMass (fun x ↦ scaleArchiveMass (w x)) r k = scaleArchiveMass (naturalFiberMass w r k) := by
  unfold fiberMass scaleArchiveMass naturalFiberMass
  rw [Nat.cast_sum,Finset.sum_div]

/-- The mass enclosures, the signed moment summaries, and the two rounded histogram
marginals. Every aggregate condition uses only finite integer arithmetic on these rows. -/
structure ArchiveIntervalInputs (w : α → ℝ) (prime : α → Prop) (score : ℕ → α → ℤ) where
  lower : α → ℕ
  upper : α → ℕ
  lower_le : ∀ x, scaleArchiveMass (lower x) ≤ w x
  le_upper : ∀ x, w x ≤ scaleArchiveMass (upper x)
  prime_mass : moment w (primeIndicator prime) = 1
  score_bounds : ∀ j, 1 ≤ j → j ≤ 7 →
    archiveScoreLo[j-1]?.getD 0 ≤ massNumeratorLo lower upper (score j) ∧
    massNumeratorHi lower upper (score j) ≤ archiveScoreHi[j-1]?.getD 0
  residual_bounds : ∀ j, 1 ≤ j → j ≤ 6 →
    archiveResidualLo[j-1]?.getD 0 ≤ massNumeratorLo lower upper
      (fun x ↦ (residualCode prime archiveScoreUnit score j x:ℤ)) ∧
    massNumeratorHi lower upper (fun x ↦ (residualCode prime archiveScoreUnit score j x:ℤ)) ≤
      archiveResidualHi[j-1]?.getD 0
  total_upper : ∑ x, upper x ≤ archiveChargeTotalUnits
  left_fibers : ∀ k, naturalFiberMass upper
      (fun x ↦ roundedResidual (residualCode prime archiveScoreUnit score 7 x)) k ≤
    naturalFiberMass (fun i ↦ (archiveChargeAt i).width) archiveChargeLeft k
  right_fibers : ∀ k, naturalFiberMass upper
      (fun x ↦ roundedResidual (residualCode prime archiveScoreUnit score 6 x)) k ≤
    naturalFiberMass (fun i ↦ (archiveChargeAt i).width) archiveChargeRight k

theorem ArchiveIntervalInputs.initial_mean {w : α → ℝ} {prime : α → Prop} {score : ℕ → α → ℤ}
    (v : ArchiveIntervalInputs w prime score) : (archivedOutwardMean:ℝ) ≤
      pairMean w (uncorrectedKernel (primeIndicator prime) (fun j x ↦ (score j x:ℝ)/archiveScoreUnit)) := by
  rw [← archivedStageIntervals_outward]
  have hs (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 7) := moment_le_of_integer_bounds w v.lower v.upper (score j)
    v.lower_le v.le_upper (v.score_bounds j h₁ h₂).1 (v.score_bounds j h₁ h₂).2
  refine uncorrectedKernel_mean_ge_outward w _ _ _ v.prime_mass (hs 1 (by decide) (by decide)).1
    (fun j hj ↦ hs (j+2) (by omega) (by omega)) ?_
  intro j hj
  have hr := v.residual_bounds (j+1) (by omega) (by omega)
  have hm := moment_le_of_integer_bounds w v.lower v.upper _ v.lower_le v.le_upper hr.1 hr.2
  simp only [residualCode_eq prime archiveScoreUnit (by decide) score]
  exact hm

def archiveKernelHeight (prime : α → Prop) (score : ℕ → α → ℤ) (j limit : ℕ) : ℕ :=
  max limit (Finset.univ.sup (residualCode prime archiveScoreUnit score j))

theorem residualCode_le_archiveKernelHeight (prime : α → Prop) (score : ℕ → α → ℤ) (j limit : ℕ) (x : α) :
    residualCode prime archiveScoreUnit score j x ≤ archiveKernelHeight prime score j limit :=
  (Finset.le_sup (s := Finset.univ) (f := residualCode prime archiveScoreUnit score j) (Finset.mem_univ x)).trans
    (le_max_right _ _)

def archiveKernel (prime : α → Prop) (score : ℕ → α → ℤ) : α → α → ℝ :=
  comparisonKernel prime archiveScoreUnit score (layerMass archiveChargeMass archiveChargeLeft)
    (layerMass archiveChargeMass archiveChargeRight) (archiveKernelHeight prime score 7 67108864)
    (archiveKernelHeight prime score 6 536870912)

theorem archiveKernel_nonprime_nonpos (prime : α → Prop) (score : ℕ → α → ℤ) {x y : α}
    (h : ¬ (prime x ∧ prime y)) : archiveKernel prime score x y ≤ 0 :=
  comparisonKernel_nonprime_nonpos prime archiveScoreUnit (by decide) score _ _
    (residualCode_le_archiveKernelHeight prime score 7 67108864 x)
    (residualCode_le_archiveKernelHeight prime score 6 536870912 y) h

private theorem layerMass_le_of_rounded_fiber_budget (w : α → ℝ) (upper : α → ℕ) (r : α → ℕ)
    (v : ArchiveChargeIndex → ℕ) (hw : ∀ x, w x ≤ scaleArchiveMass (upper x))
    (hbudget : ∀ k, naturalFiberMass upper (fun x ↦ roundedResidual (r x)) k ≤
      naturalFiberMass (fun i ↦ (archiveChargeAt i).width) v k) (s : ℕ) :
    layerMass w r s ≤ layerMass archiveChargeMass v s := by
  let hi (x : α) := scaleArchiveMass (upper x)
  have hhi : ∀ x, 0 ≤ hi x := fun x ↦ by unfold hi scaleArchiveMass; positivity
  calc
    _ ≤ layerMass hi r s := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hw x) ?_
      unfold layerIndicator; split <;> norm_num
    _ ≤ layerMass hi (fun x ↦ roundedResidual (r x)) s :=
      layerMass_mono_codes hi hhi (fun x ↦ le_roundedResidual (r x)) s
    _ ≤ _ := by
      refine layerMass_le_of_fiberMass_le hi archiveChargeMass _ v (fun k ↦ ?_) s
      change fiberMass (fun x ↦ scaleArchiveMass (upper x)) _ k ≤
        fiberMass (fun i ↦ scaleArchiveMass (archiveChargeAt i).width) v k
      rw [fiberMass_scaled,fiberMass_scaled]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbudget k) (by positivity)

theorem ArchiveIntervalInputs.terminal_bound {w : α → ℝ} {prime : α → Prop} {score : ℕ → α → ℤ}
    (v : ArchiveIntervalInputs w prime score) :
    pairMean w (terminalCharge (residualCode prime archiveScoreUnit score 7)
      (residualCode prime archiveScoreUnit score 6) (layerMass archiveChargeMass archiveChargeLeft)
      (layerMass archiveChargeMass archiveChargeRight) (archiveKernelHeight prime score 7 67108864)
      (archiveKernelHeight prime score 6 536870912) archiveScoreUnit) ≤ (archivedRoundedCharge:ℝ) := by
  have hw (x : α) : 0 ≤ w x := (show 0 ≤ scaleArchiveMass (v.lower x) from by unfold scaleArchiveMass; positivity).trans (v.lower_le x)
  have hT : totalMass w ≤ archiveChargeTotal := by
    refine (Finset.sum_le_sum fun x _ ↦ v.le_upper x).trans ?_
    unfold scaleArchiveMass archiveChargeTotal
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast v.total_upper) (by positivity)
  refine (terminalCharge_mean_le_coupling w hw _ _ archiveChargeMass archiveChargeMass_nonneg
    archiveChargeLeft archiveChargeRight archiveCharge_comonotone hT _ _ _
    (fun i ↦ (archiveCharge_bounds i).1.trans (le_max_left _ _))
    (fun i ↦ (archiveCharge_bounds i).2.trans (le_max_left _ _))
    (fun s _ ↦ layerMass_le_of_rounded_fiber_budget w v.upper _ _ v.le_upper v.left_fibers s)
    (fun s _ ↦ layerMass_le_of_rounded_fiber_budget w v.upper _ _ v.le_upper v.right_fibers s)).trans_eq
    archivedRoundedCharge_eq

theorem ArchiveIntervalInputs.positive_mean {w : α → ℝ} {prime : α → Prop} {score : ℕ → α → ℤ}
    (v : ArchiveIntervalInputs w prime score) :
    (7/100000:ℝ) < pairMean w (archiveKernel prime score) - (archivedHaloAllowance:ℝ) := by
  unfold archiveKernel comparisonKernel
  rw [pairMean_sub]
  have h : (7/100000:ℝ) < (archivedOutwardMean:ℝ) - (archivedRoundedCharge:ℝ) - (archivedHaloAllowance:ℝ) := by
    have h' : ((7/100000:ℚ):ℝ) < ((archivedOutwardMean - archivedRoundedCharge - archivedHaloAllowance:ℚ):ℝ) :=
      by exact_mod_cast archivedRoundedNet_bound
    push_cast at h'
    exact h'
  exact h.trans_le (sub_le_sub_right (sub_le_sub v.initial_mean v.terminal_bound) _)

#print axioms ArchiveIntervalInputs.initial_mean
#print axioms archiveKernel_nonprime_nonpos
#print axioms ArchiveIntervalInputs.terminal_bound
#print axioms ArchiveIntervalInputs.positive_mean

end
end GoldbachT12.T12
