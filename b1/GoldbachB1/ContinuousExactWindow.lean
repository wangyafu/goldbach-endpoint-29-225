import GoldbachB1.ExactGridWindow
import GoldbachB1.SampledStepWindow
import GoldbachT12.Endpoint.BranchClosure

/-! Exact-exponent whole-factor step windows on the continuous circle. -/

open Finset Goldbach

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem squareIntegral_stepWindow_of_comb_variance {X d N : ℕ}
    (hX : 0 < X) (hd : 0 < d) (hdX : d ≤ X) (hN : N ≤ 2 * X) {w t C : ℝ}
    (ht : t ≤ 1) (hw : (d : ℝ) / X ≤ w) (hC : 0 ≤ C) (u : ℕ → ℂ)
    (hcoeff : ∑ n ∈ Ioc 0 N, ‖u n‖ ^ 2 ≤ C * (X : ℝ))
    (hvar :
      let H := rankWindowLength X d (min (1 / 2) (w + (d : ℝ) / P X))
      gridMean (P X) (grid (P X)) (fun α ↦
        finiteTransform N u (α : Torus) * negativeBlock H ((d : ℝ) * α)) ≤
        C * (X : ℝ) * ((H : ℝ) + (H : ℝ) ^ 2 / ((X : ℝ) ^ t))) :
    squareIntegral (stepWindow d w) (finiteTransform N u) ≤
      (256 + Real.pi ^ 2 / 4) * C * (X : ℝ) * (w + (X : ℝ) ^ (-t)) := by
  let F := finiteTransform N u
  let ε := Real.sqrt (Real.pi ^ 2 * C / 8)
  let w' := min (1 / 2) (w + (d : ℝ) / P X)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hεsq : ε ^ 2 = Real.pi ^ 2 * C / 8 := Real.sq_sqrt (by positivity)
  have hgrid := grid_stepWindow_mass_exact (w := w') hX hd hdX (by positivity : 0 ≤ C * (X : ℝ))
    (fun α ↦ F (α : Torus)) hvar
  have hwcap : max w' ((d : ℝ) / X) ≤ 2 * w := sampled_stepWidth_le hX hw
  have ht₀ : 0 ≤ (X : ℝ) ^ (-t) := Real.rpow_nonneg hx.le _
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ (d : ℝ) / X).trans hw
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have htail : 1 ≤ (X : ℝ) * (w + (X : ℝ) ^ (-t)) := by
    calc
      1 ≤ (X : ℝ) ^ (1 + -t) := Real.one_le_rpow hx₁ (by linarith)
      _ = (X : ℝ) * (X : ℝ) ^ (-t) := by rw [Real.rpow_add hx, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw₀) hx.le
  have herr : ∀ k < P X, ∀ y ∈ meshCell (P X) k,
      ‖F (y : Torus) - F (α_k X k : Torus)‖ ≤ ε := by
    intro k _ y hy
    exact finiteTransform_frontier_mesh_error hX hN hy hC u hcoeff
  calc
    _ ≤ 2 * gridMean (P X) (srWitness X (grid (P X)) d w') (fun α ↦ F (α : Torus)) + 2 * ε ^ 2 :=
      squareIntegral_stepWindow_sampled X d w (Endpoint.continuous_finiteTransform N u) hε herr
    _ ≤ 2 * (64 * (C * X) * (max w' ((d : ℝ) / X) + (X : ℝ) ^ (-t))) + 2 * ε ^ 2 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hgrid (by norm_num : (0 : ℝ) ≤ 2)) _
    _ ≤ 2 * (64 * (C * X) * (2 * (w + (X : ℝ) ^ (-t)))) + 2 * ε ^ 2 := by
      have hw' : max w' ((d : ℝ) / X) + (X : ℝ) ^ (-t) ≤ 2 * (w + (X : ℝ) ^ (-t)) := by
        linarith only [hwcap, ht₀]
      have hW := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 64 * (C * (X : ℝ)) by positivity)
      exact add_le_add_left (mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 2)) _
    _ ≤ 2 * (64 * (C * X) * (2 * (w + (X : ℝ) ^ (-t)))) +
         (Real.pi ^ 2 * C / 4) * ((X : ℝ) * (w + (X : ℝ) ^ (-t))) := by
      apply add_le_add_right
      rw [hεsq, show 2 * (Real.pi ^ 2 * C / 8) = Real.pi ^ 2 * C / 4 by ring]
      exact le_mul_of_one_le_right (by positivity) htail
    _ = _ := by ring

#print axioms squareIntegral_stepWindow_of_comb_variance

end

end GoldbachT12.B1
