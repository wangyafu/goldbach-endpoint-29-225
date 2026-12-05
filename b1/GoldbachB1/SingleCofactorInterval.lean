import GoldbachB1.SinglePrimeBranch

/-! Once the marked divisor and prefix are fixed, every L16 log window gives
an integer interval for the remaining Type I cofactor. -/

open Finset

namespace GoldbachT12.B1

open L16

noncomputable section

theorem singlePrimeLabels_mem_factorLabels {k m d : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hk : d.primeFactorsList.length = k) : singlePrimeLabels k m d ∈ factorLabels (k + 1) m := by
  refine mem_factorLabels.mpr ⟨?_, Or.inl hm.ne'⟩
  rw [Fin.prod_univ_succ, singlePrimeLabels, Fin.cons_zero]
  simp only [Fin.cons_succ, ← List.prod_ofFn, ofFn_orderedPrimeLabels hk,
    Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd hm).ne']
  exact Nat.div_mul_cancel hd

theorem singlePrimeLabels_mul_cofactor {k m d j : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    singlePrimeLabels k (j * m) d = restoreFactor 0 j (singlePrimeLabels k m d) := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd hm
  have hq : (j * m) / d = j * (m / d) := by
    calc
      _ = (j * (d * (m / d))) / d := congrArg (fun a : ℕ ↦ (j * a) / d) (Nat.mul_div_cancel' hd).symm
      _ = (d * (j * (m / d))) / d := by ac_rfl
      _ = _ := Nat.mul_div_cancel_left _ hd₀
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [singlePrimeLabels, restoreFactor, hq]
  · simp [singlePrimeLabels, restoreFactor]

theorem singleCofactor_interval {k m d X : ℕ} (hm : 0 < m) (hd : d ∣ m) (hk : d.primeFactorsList.length = k)
    (W : Finset (BranchLogForm (k + 1))) :
    ∃ lo hi : ℕ, hi ≤ X ∧ ∀ j ∈ Icc 1 X,
      (∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) ↔ lo < j ∧ j ≤ hi := by
  let v := singlePrimeLabels k m d
  let w (g : BranchLogForm (k + 1)) : AffineLogWindow := ⟨g.output + g.factor 0, g.value m v, g.strict⟩
  obtain ⟨l, r, _, hr, hinterval⟩ := affine_log_integer_interval W w
    (by decide : 0 < (1 : ℕ)) (by omega : 1 ≤ X + 1)
  refine ⟨l - 1, r - 1, by omega, ?_⟩
  intro j hj
  obtain ⟨h1, hX⟩ := mem_Icc.mp hj
  have hj₀ : 0 < j := h1
  have hj' : j ∈ Ico 1 (X + 1) := mem_Ico.mpr ⟨h1, by omega⟩
  have hv := singlePrimeLabels_mem_factorLabels hm hd hk
  have hform (g : BranchLogForm (k + 1)) :
      g.Holds (j * m) (singlePrimeLabels k (j * m) d) ↔ (w g).Holds j := by
    rw [singlePrimeLabels_mul_cofactor hm hd]
    unfold BranchLogForm.Holds AffineLogWindow.Holds
    rw [g.restore_value 0 hj₀ hm hv]
  calc
    _ ↔ ∀ g ∈ W, (w g).Holds j := by simp only [hform]
    _ ↔ j ∈ Ico l r := by simp [hinterval j, hj']
    _ ↔ _ := by rw [mem_Ico]; omega

#print axioms singleCofactor_interval

end

end GoldbachT12.B1
