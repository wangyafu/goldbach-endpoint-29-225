import GoldbachT12.Comparison.HomogeneousSeries
import Mathlib.Tactic.Linarith

/-! A certified total-degree geometric tail, with the ratio of the first omitted degree. -/

open scoped BigOperators

namespace GoldbachT12.T12

private theorem degree_ratio_decreasing {k n m : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m) :
    ((m+k:ℕ):ℝ)/((m+1:ℕ):ℝ) ≤ ((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  have hk' : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hm' : 0 ≤ (m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast hnm)
  nlinarith only [mul_nonneg hk' hm']

theorem completeHomogeneous_geometric_bound {k : ℕ} (hk : 1 ≤ k) (ρ : Fin k → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hρ : ∀ i, 0 ≤ ρ i) (hle : ∀ i, ρ i ≤ R) (n j : ℕ) :
    completeHomogeneous ρ (j+n) ≤ completeHomogeneous ρ n * ((((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R)^j := by
  let q : ℝ := (((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R
  change completeHomogeneous ρ (j+n) ≤ completeHomogeneous ρ n * q^j
  have hq : 0 ≤ q := by dsimp [q]; positivity
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add,pow_succ]
    calc
      _ ≤ ((((j+n+k:ℕ):ℝ)/((j+n+1:ℕ):ℝ))*R)*completeHomogeneous ρ (j+n) :=
        completeHomogeneous_ratio ρ hρ hle (j+n)
      _ ≤ q*(completeHomogeneous ρ n*q^j) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (degree_ratio_decreasing hk (by omega)) hR) ih
          (completeHomogeneous_nonneg ρ hρ (j+n)) hq
      _ = _ := by ring

theorem inverse_product_total_degree_error {k : ℕ} (hk : 1 ≤ k) {u ρ : Fin k → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < 1) (hρ : ∀ i, |u i| ≤ ρ i) (hle : ∀ i, ρ i ≤ R) (n : ℕ)
    (hq₁ : (((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R < 1) :
    |(∏ i, (1-u i)⁻¹) - ∑ j ∈ Finset.range n, completeHomogeneous u j| ≤
      completeHomogeneous ρ n / (1-(((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R) := by
  let q : ℝ := (((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hρ₀ (i : Fin k) : 0 ≤ ρ i := (abs_nonneg _).trans (hρ i)
  have hu := hasSum_completeHomogeneous u (fun i ↦ (hρ i).trans_lt ((hle i).trans_lt hR₁))
  have hgeometric : Summable (fun j : ℕ ↦ completeHomogeneous ρ n*q^j) :=
    ((hasSum_geometric_of_norm_lt_one (show ‖q‖ < 1 by simpa only [Real.norm_eq_abs,abs_of_nonneg hq] using hq₁)).mul_left _).summable
  have hbound (j : ℕ) : ‖completeHomogeneous u (j+n)‖ ≤ completeHomogeneous ρ n*q^j := by
    rw [Real.norm_eq_abs]
    exact (abs_completeHomogeneous_le hρ (j+n)).trans (completeHomogeneous_geometric_bound hk ρ hR hρ₀ hle n j)
  have htail := hgeometric.of_nonneg_of_le (fun j ↦ norm_nonneg (completeHomogeneous u (j+n))) hbound
  have he := hu.summable.sum_add_tsum_nat_add n
  rw [hu.tsum_eq] at he
  have hrewrite : (∏ i, (1-u i)⁻¹) - ∑ j ∈ Finset.range n, completeHomogeneous u j =
      ∑' j : ℕ, completeHomogeneous u (j+n) := by linarith only [he]
  rw [hrewrite,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' j : ℕ, ‖completeHomogeneous u (j+n)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' j : ℕ, completeHomogeneous ρ n*q^j := htail.tsum_le_tsum hbound hgeometric
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq₁]; rfl

#print axioms completeHomogeneous_geometric_bound
#print axioms inverse_product_total_degree_error

end GoldbachT12.T12
