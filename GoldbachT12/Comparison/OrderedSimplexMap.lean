import GoldbachT12.Comparison.SimplexAffineVolume
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin

/-! The triangular map from weighted gaps to sorted coordinates. -/

open MeasureTheory Set
open scoped BigOperators Matrix

namespace GoldbachT12.T12

noncomputable section

def orderedGapWeight {n : ℕ} (j : Fin n) : ℝ := (n+1-j.val : ℕ)

theorem orderedGapWeight_pos {n : ℕ} (j : Fin n) : 0 < orderedGapWeight j := by
  unfold orderedGapWeight
  exact_mod_cast (show 0 < n+1-j.val by omega)

def orderedGapMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if j ≤ i then (orderedGapWeight j)⁻¹ else 0

private theorem prod_fin_offset_two (n : ℕ) : (∏ j : Fin n, (j.val+2 : ℝ)) = (n+1).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

theorem orderedGapMatrix_det (n : ℕ) : (orderedGapMatrix n).det = ((n+1).factorial : ℝ)⁻¹ := by
  rw [Matrix.det_of_isLowerTriangular _ (by
    intro i j hij
    exact if_neg (not_le.mpr hij))]
  simp only [orderedGapMatrix, le_refl, if_true, Finset.prod_inv_distrib]
  congr 1
  rw [← prod_fin_offset_two]
  calc
    (∏ j : Fin n, orderedGapWeight j) = ∏ j : Fin n, ((Fin.rev j).val+2 : ℝ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      unfold orderedGapWeight
      exact_mod_cast (show n+1-j.val = (Fin.rev j).val+2 by simp only [Fin.val_rev]; omega)
    _ = _ := Equiv.prod_comp Fin.revPerm (fun j ↦ (j.val+2 : ℝ))

def orderedGapEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofIsUnitDet (f := (orderedGapMatrix n).toLin')
    (v := Pi.basisFun ℝ (Fin n)) (v' := Pi.basisFun ℝ (Fin n)) (by
      change IsUnit (LinearMap.toMatrix' (orderedGapMatrix n).toLin').det
      rw [LinearMap.toMatrix'_toLin', orderedGapMatrix_det, isUnit_iff_ne_zero]
      positivity)

def orderedGapMap (n : ℕ) (t : ℝ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  simplexAffineMap (orderedGapEquiv n) (fun _ ↦ t)

theorem orderedGapMap_apply {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    orderedGapMap n t x i = t + ∑ j ∈ Finset.Iic i, x j / orderedGapWeight j := by
  change t + ((orderedGapMatrix n).toLin' x) i = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, orderedGapMatrix, ite_mul, zero_mul, div_eq_inv_mul]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

theorem orderedGapMap_volume {n : ℕ} (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (orderedGapMap n t '' coordinateSimplex n R) =
      R^n / ((n.factorial : ℝ) * (n+1).factorial) := by
  unfold orderedGapMap
  rw [simplexAffineImage_volume_real_of_radius _ _ hR]
  have hd : LinearMap.det (orderedGapEquiv n).toLinearMap = (orderedGapMatrix n).det :=
    LinearMap.det_toLin' _
  rw [hd, orderedGapMatrix_det, abs_of_pos (by positivity : 0 < ((n+1).factorial : ℝ)⁻¹)]
  ring

#print axioms orderedGapMatrix_det
#print axioms orderedGapMap_apply
#print axioms orderedGapMap_volume

end
end GoldbachT12.T12
