import GoldbachB1.ContinuousExactWindow
import Goldbach.SieveRangeShellAuxFourier

/-! Transfer a full range of grid comb variances without a separate
coefficient hypothesis. The length-one comb supplies the coefficient norm. -/

open Finset Filter MeasureTheory Goldbach Goldbach.PowerSavingRankRange

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem finiteTransform_eq_frontier_expSum (N : ℕ) (u : ℕ → ℂ) (α : ℝ) :
    finiteTransform N u (α : Torus) = expSum u N α := by
  have hI : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold finiteTransform expSum
  rw [hI]
  refine sum_congr rfl fun n _ ↦ congrArg (u n * ·) ?_
  rw [phase, fourier_coe_apply, Goldbach.e]
  congr 1
  norm_num
  ring

theorem squareIntegral_finiteTransform_eq_gridMean (X : ℕ) (u : ℕ → ℂ) :
    squareIntegral Set.univ (finiteTransform (Y X) u) =
      gridMean (P X) (grid (P X)) (expSum u (Y X)) := by
  have hI : Ioc 0 (Y X) = Icc 1 (Y X) := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold squareIntegral finiteTransform
  rw [MeasureTheory.setIntegral_univ, integral_sq_finite_fourier, hI, SieveRangeShell.full_grid_parseval]

theorem squareIntegral_finiteTransform_le_gridMean {X N : ℕ} (hN : N ≤ Y X) (u v : ℕ → ℂ)
    (h : ∀ n ∈ Ioc 0 N, ‖u n‖ ≤ ‖v n‖) :
    squareIntegral Set.univ (finiteTransform N u) ≤
      gridMean (P X) (grid (P X)) (expSum v (Y X)) := by
  rw [← squareIntegral_finiteTransform_eq_gridMean]
  unfold squareIntegral finiteTransform
  simp only [MeasureTheory.setIntegral_univ, integral_sq_finite_fourier]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖v n‖ ^ 2 := sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hN) fun _ _ _ ↦ sq_nonneg _

theorem squareIntegral_finiteTransform_scale_eq_gridMean (X : ℕ) (c : ℂ) (u : ℕ → ℂ) :
    squareIntegral Set.univ (finiteTransform (Y X) (fun n ↦ c * u n)) =
      ‖c‖ ^ 2 * gridMean (P X) (grid (P X)) (expSum u (Y X)) := by
  rw [squareIntegral_finiteTransform_eq_gridMean]
  simp only [SieveRangeShell.full_grid_parseval, norm_mul, mul_pow, mul_sum]

theorem expSum_const_mul (c : ℂ) (u : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    expSum (fun n ↦ c * u n) N α = c * expSum u N α := by
  simp only [expSum, mul_sum, mul_assoc]

theorem gridMean_const_mul (M : ℕ) (E : Finset ℕ) (c : ℂ) (G : ℝ → ℂ) :
    gridMean M E (fun α ↦ c * G α) = ‖c‖ ^ 2 * gridMean M E G := by
  unfold gridMean
  simp only [norm_mul, mul_pow, ← mul_sum, mul_div_assoc]

/-- Parseval bounds the second factor from its coefficients. The same
constant then controls the quadratic and mixed norms of every row. -/
theorem eventually_wholeCircle_of_coefficient_bound {ι : Type*} [Fintype ι]
    (F : ℕ → ι → Torus → ℂ) (v : ℕ → ι → ℕ → ℂ)
    (hLp : ∀ X i, MemLp (F X i) 2 haar) {D : ℝ}
    (hWhole : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      squareIntegral Set.univ (F X i) ≤ C * X * logScale X ^ 2)
    (hCoeff : ∀ᶠ X : ℕ in atTop, ∀ i n, ‖v X i n‖ ≤ D * logScale X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ i,
      let V := finiteTransform X (v X i)
      squareIntegral Set.univ (F X i) + squareIntegral Set.univ V ≤ 2 * K * X * logScale X ^ 2 ∧
        mixedIntegral Set.univ (F X i) V ≤ K * X * logScale X ^ 2 := by
  choose C hC hEach using hWhole
  let K := 1 + D ^ 2 + ∑ i : ι, C i
  have hSum : 0 ≤ ∑ i : ι, C i := sum_nonneg fun i _ ↦ (hC i).le
  have hK : 0 < K := by dsimp only [K]; linarith only [sq_nonneg D, hSum]
  have hDK : D ^ 2 ≤ K := by dsimp only [K]; linarith only [hSum]
  have hCK (i : ι) : C i ≤ K := by
    have h := single_le_sum (s := (univ : Finset ι)) (fun j _ ↦ (hC j).le) (mem_univ i)
    dsimp only [K]
    linarith only [h, sq_nonneg D]
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_all.mpr hEach, hCoeff] with X hF hV
  intro i
  let V := finiteTransform X (v X i)
  let N := K * (X : ℝ) * logScale X ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hFx : squareIntegral Set.univ (F X i) ≤ N := (hF i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCK i) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hVx : squareIntegral Set.univ V ≤ N := by
    unfold V squareIntegral finiteTransform
    rw [setIntegral_univ, integral_sq_finite_fourier]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 X, (D * logScale X) ^ 2 :=
        sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hV i n) 2
      _ = D ^ 2 * (X : ℝ) * logScale X ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
        ring
      _ ≤ N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (Nat.cast_nonneg _)) (sq_nonneg _)
  have hMix : mixedIntegral Set.univ (F X i) V ≤ N := by
    apply mixed_cauchy_le (hLp X i) (Endpoint.finiteTransform_memLp ..) hN
    exact (mul_le_mul hFx hVx (squareIntegral_nonneg _ _) hN).trans_eq (by ring)
  refine ⟨?_, hMix⟩
  dsimp only [N] at hFx hVx
  linarith only [hFx, hVx]

private theorem negativeBlock_length_one (z : ℝ) : negativeBlock 1 z = 1 := by
  have h : e 0 = 1 := (Fourier.e_eq_one_iff 0).mpr ⟨0, by simp⟩
  norm_num [negativeBlock, range_one, h]

/-- This is the continuous endpoint window with the same exponent as the
integer-grid variance. The common factor `A` may include all log powers. -/
theorem squareIntegral_stepWindow_of_expSum_variance {X d : ℕ} (hX : 0 < X) (hd : 0 < d)
    (hdX : d ≤ X) {w t A : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hw : (d : ℝ) / X ≤ w)
    (hA : 0 ≤ A) (u : ℕ → ℂ)
    (hvar : ∀ H : ℕ, 1 ≤ H → d * H ≤ X →
      gridMean (P X) (grid (P X)) (fun α ↦ expSum u (Y X) α * negativeBlock H ((d : ℝ) * α)) ≤
        A * ((H : ℝ) + (H : ℝ) ^ 2 / ((X : ℝ) ^ t))) :
    squareIntegral (stepWindow d w) (finiteTransform (Y X) u) ≤
      (512 + Real.pi ^ 2 / 2) * A * (w + (X : ℝ) ^ (-t)) := by
  let C := 2 * A / (X : ℝ)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCX : C * (X : ℝ) = 2 * A := div_mul_cancel₀ _ hx.ne'
  have hcoeff : ∑ n ∈ Ioc 0 (Y X), ‖u n‖ ^ 2 ≤ C * (X : ℝ) := by
    have hI : Ioc 0 (Y X) = Icc 1 (Y X) := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    have hv := hvar 1 le_rfl (by simpa only [mul_one] using hdX)
    simp only [negativeBlock_length_one, mul_one, Nat.cast_one, one_pow] at hv
    rw [hI, ← SieveRangeShell.full_grid_parseval, hCX]
    have htwo : 1 + 1 / ((X : ℝ) ^ t) ≤ 2 := by
      have hinv := (div_le_one (Real.rpow_pos_of_pos hx t)).mpr (Real.one_le_rpow hx₁ ht₀)
      linarith only [hinv]
    exact hv.trans ((mul_le_mul_of_nonneg_left htwo hA).trans_eq (mul_comm _ _))
  have hv := squareIntegral_stepWindow_of_comb_variance hX hd hdX (le_refl (2 * X)) ht₁ hw hC u hcoeff (by
    dsimp only
    let w' := min (1 / 2) (w + (d : ℝ) / P X)
    let H := rankWindowLength X d w'
    obtain ⟨hH, hdH, -, -⟩ := rankWindowLength_bounds hX hd hdX w'
    simp only [finiteTransform_eq_frontier_expSum, hCX]
    exact (hvar H hH hdH).trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)))
  calc
    _ ≤ (256 + Real.pi ^ 2 / 4) * C * (X : ℝ) * (w + (X : ℝ) ^ (-t)) := hv
    _ = _ := by rw [mul_assoc _ C, hCX]; ring

#print axioms finiteTransform_eq_frontier_expSum
#print axioms squareIntegral_finiteTransform_eq_gridMean
#print axioms squareIntegral_finiteTransform_le_gridMean
#print axioms squareIntegral_finiteTransform_scale_eq_gridMean
#print axioms expSum_const_mul
#print axioms gridMean_const_mul
#print axioms eventually_wholeCircle_of_coefficient_bound
#print axioms squareIntegral_stepWindow_of_expSum_variance

end

end GoldbachT12.B1
