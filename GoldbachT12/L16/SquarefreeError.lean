import GoldbachT12.L16.L2Error
import GoldbachT12.L15.PrimeDivisors

/-! The loss from dropping squarefreeness among rough outputs. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.L16

noncomputable section

def squareMultiples (X N : ℕ) : Finset ℕ :=
  (Finset.Icc N X).biUnion fun p ↦ (Finset.Ioc 0 X).filter (fun n ↦ p*p ∣ n)

private theorem sum_inverse_squares_le (N k : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range k, ((N+j : ℕ) : ℝ)⁻¹ ^ 2 ≤
      ((N : ℝ) - 1)⁻¹ - ((N+k : ℕ) - 1 : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hp : (1:ℝ) < ((N+k : ℕ) : ℝ) := by exact_mod_cast (show 1 < N+k by omega)
    have ht : (((N+k : ℕ) : ℝ)⁻¹)^2 ≤ (((N+k : ℕ) : ℝ)-1)⁻¹ - (((N+k : ℕ) : ℝ))⁻¹ := by
      have hp0 : (0:ℝ) < ((N+k : ℕ) : ℝ) := zero_lt_one.trans hp
      have hp1 := sub_pos.mpr hp
      field_simp
      linarith
    push_cast at ht ih ⊢
    rw [show (N:ℝ) + ((k:ℝ) + 1) - 1 = (N:ℝ) + (k:ℝ) by ring]
    linarith only [ht, ih]

theorem squareMultiples_card_le (X N : ℕ) (hN : 2 ≤ N) :
    ((squareMultiples X N).card : ℝ) ≤ (X : ℝ) / ((N : ℝ) - 1) := by
  calc
    _ ≤ ∑ p ∈ Finset.Icc N X, ((X / (p*p) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le.trans_eq (by simp only [Nat.Ioc_filter_dvd_card_eq_div]) :
        (squareMultiples X N).card ≤ _)
    _ ≤ ∑ p ∈ Finset.Icc N X, (X : ℝ) * ((p : ℝ)⁻¹)^2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := (Finset.mem_Icc.mp hp).1; omega)
      have h : ((X/(p*p) : ℕ) : ℝ) ≤ (X : ℝ) / ((p:ℝ)*(p:ℝ)) :=
        (le_div_iff₀ (mul_pos hp' hp')).2 (by exact_mod_cast Nat.div_mul_le_self X (p*p))
      simpa only [div_eq_mul_inv, mul_inv, pow_two] using h
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      exact (sum_inverse_squares_le N (X+1-N) hN).trans (sub_le_self _ (inv_nonneg.mpr (by
        apply sub_nonneg.mpr
        exact_mod_cast (show 1 ≤ N+(X+1-N) by omega))))

theorem dropping_squarefree_fourier_error (X N : ℕ) (hN : 2 ≤ N) (w : ℕ → ℂ) {A : ℝ}
    (hw : ∀ n ∈ Finset.Ioc 0 X, ‖w n‖ ≤ A)
    (hrough : ∀ n ∈ Finset.Ioc 0 X, w n ≠ 0 → Rough (N : ℝ) n) :
    (∫ α : Torus, ‖∑ n ∈ Finset.Ioc 0 X,
      (if Squarefree n then 0 else w n) * phase (n : ℤ) α‖^2 ∂haar) ≤
        (X : ℝ) / ((N : ℝ)-1) * A^2 := by
  classical
  rw [integral_sq_finite_fourier]
  have hsq (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) (hn' : n ∉ squareMultiples X N) :
      (if Squarefree n then (0:ℂ) else w n) = 0 := by
    by_cases h : w n = 0
    · simp [h]
    · have hr := hrough n hn h
      have hs : Squarefree n := by
        refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpd ↦ hn' ?_
        have hpn : p ∣ n := (dvd_mul_right p p).trans hpd
        have hNZ : N ≤ p := by exact_mod_cast hr.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hr.1⟩)
        have hpX := (Nat.le_of_dvd (Finset.mem_Ioc.mp hn).1 hpn).trans (Finset.mem_Ioc.mp hn).2
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_Icc.mpr ⟨hNZ,hpX⟩,Finset.mem_filter.mpr ⟨hn,hpd⟩⟩
      simp [hs]
  have hsub : squareMultiples X N ⊆ Finset.Ioc 0 X := fun _ hn ↦
    (Finset.mem_filter.mp (Finset.mem_biUnion.mp hn).choose_spec.2).1
  calc
    _ = ∑ n ∈ squareMultiples X N, ‖if Squarefree n then (0:ℂ) else w n‖^2 := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hn'
      simp [hsq n hn hn']
    _ ≤ ∑ _n ∈ squareMultiples X N, A^2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      by_cases h : Squarefree n
      · simpa only [if_pos h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg A
      · rw [if_neg h]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw n (hsub hn)) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (squareMultiples_card_le X N hN) (sq_nonneg _)

#print axioms squareMultiples_card_le
#print axioms dropping_squarefree_fourier_error

end
end GoldbachT12.L16
