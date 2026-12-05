import GoldbachT12.L15.PrimeCharge
import GoldbachT12.L15.StepWindows

/-! The high-row contribution in L15, with the short-prime divisor charge. -/

open scoped BigOperators
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem continuous_primeRow (p : ProbabilityWeight) (M N : ℕ) (A : Finset ℕ) :
    Continuous (primeRow p M N A) := by
  have h : Continuous (fun α ↦ (primeRow p M N A α : ℂ)) := by
    simp_rw [primeRow_expansion]
    exact continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_dirichletBlock N).comp (continuous_zsmul j))
  exact Complex.continuous_re.comp h

def highRows (p : ProbabilityWeight) (M N : ℕ) (A : Finset ℕ) (v : ℝ) (U : Set Torus) : Set Torus :=
  U ∩ {α | v * N ≤ primeRow p M N A α}

theorem measurableSet_highRows (p : ProbabilityWeight) (M N : ℕ) (A : Finset ℕ) (v : ℝ) {U : Set Torus}
    (hU : MeasurableSet U) : MeasurableSet (highRows p M N A v U) :=
  hU.inter (isClosed_le continuous_const (continuous_primeRow p M N A)).measurableSet

private theorem norm_block_zsmul_eq_natAbs (N : ℕ) (j : ℤ) (α : Torus) :
    ‖dirichletBlock N (j • α)‖ = ‖dirichletBlock N (j.natAbs • α)‖ := by
  cases j with
  | ofNat j => rfl
  | negSucc j =>
    change ‖dirichletBlock N ((-((j + 1 : ℕ) : ℤ)) • α)‖ = _
    rw [neg_smul, norm_dirichletBlock_neg]
    rfl

/-- The high-row integral in (7), before inserting the logarithmic-size parameters. -/
theorem integrate_highRows {μ : Measure Torus} {U : Set Torus} (hU : MeasurableSet U)
    (p : ProbabilityWeight) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ico N (2 * N)) (hprime : ∀ n ∈ A, Nat.Prime n)
    {X P v B ξ D : ℝ} (hX : 0 < X) (hP : 0 ≤ P) (hspan : p.HasSpanAtMost P)
    (hv : 0 < v) (hdiag : (N : ℝ) * p.squareMass ≤ v / 4)
    (hPX : P / (X * N) ≤ 1 / 2) (hB : 0 ≤ B) (hξ : 0 ≤ ξ) (hD : 0 ≤ D)
    (hDcount : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) ≤ D)
    {φ : Torus → ℝ} (hφ : Integrable φ μ) (hφ₀ : ∀ α, 0 ≤ φ α)
    (ψ : ℕ → Torus → ℝ)
    (hψ : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X →
      Integrable (ψ d) μ ∧ (∀ α, 0 ≤ ψ d α) ∧ (∀ α ∈ U, φ α ≤ ψ d α) ∧
        ∀ w : ℝ, (d : ℝ) / X ≤ w → w ≤ 1 / 2 → ∫ α in stepWindow d w, ψ d α ∂μ ≤ B * (w + ξ)) :
    ∫ α in highRows p M N A v U, φ α ∂μ ≤
      (D * B * ((Nat.clog 2 N : ℝ) + 1 + 2 * N * (P / (X * N) + ξ))) / (3 * v * N / 4) := by
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let G := highRows p M N A v U
  let J := (rowFrequencies (2 * M)).erase 0
  let k (j : ℤ) (α : Torus) := ‖dirichletBlock N (j • α)‖
  let cost (_ : ℕ) (j : ℤ) := ∫ α in U, φ α * k j α ∂μ
  let Q : ℝ := (Nat.clog 2 N : ℝ) + 1 + 2 * N * (P / (X * N) + ξ)
  have hG : MeasurableSet G := measurableSet_highRows p M N A v hU
  have hGS : G ⊆ U := Set.inter_subset_left
  have hJ : (0 : ℤ) ∉ J := Finset.notMem_erase 0 _
  have hAc : (A.card : ℝ) ≤ (N : ℝ) := by
    have hA' := Finset.card_le_card hA
    rw [Nat.card_Ico, show 2 * N - N = N by omega] at hA'
    exact_mod_cast hA'
  have hdiag' : (N : ℝ) * (A.card : ℝ) * p.squareMass ≤ v * N / 4 := calc
    _ = (A.card : ℝ) * ((N : ℝ) * p.squareMass) := by ring
    _ ≤ (N : ℝ) * (v / 4) := mul_le_mul hAc hdiag
      (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _ ) |> mul_nonneg hN'.le) hN'.le
    _ = _ := by ring
  have hrow (α : Torus) (hα : α ∈ G) :
      3 * v * N / 4 ≤ ∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * k j α := by
    have h := primeRow_upper p hM N A α
    have hr : v * N ≤ primeRow p M N A α := hα.2
    linarith
  have hk (j : ℤ) : Integrable (fun α ↦ φ α * k j α) μ := by
    have hc : Continuous (k j) := ((continuous_dirichletBlock N).comp (continuous_zsmul j)).norm
    exact hφ.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun α ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_dirichletBlock_le N _))
  have hi (n : ℕ) (j : ℤ) : Integrable (fun α ↦ correlation p (j * n) * (φ α * k j α)) μ :=
    (hk j).const_mul _
  have hlocal : (3 * v * N / 4) * (∫ α in G, φ α ∂μ) ≤ ∑ n ∈ A, ∑ j ∈ J,
      correlation p (j * n) * cost n j := calc
    _ = ∫ α in G, (3 * v * N / 4) * φ α ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ α in G, ∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * (φ α * k j α) ∂μ := by
      refine setIntegral_mono_on (hφ.const_mul _).integrableOn
        (integrable_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun j _ ↦ (hi n j).integrableOn)))
        hG fun α hα ↦ ?_
      have hm := mul_le_mul_of_nonneg_right (hrow α hα) (hφ₀ α)
      simp only [Finset.sum_mul] at hm
      convert hm using 1
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * ∫ α in G, φ α * k j α ∂μ := by
      rw [integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun j _ ↦ (hi n j).integrableOn))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ (hi n j).integrableOn)]
      simp only [integral_const_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hk j).integrableOn
        (Filter.Eventually.of_forall (fun α ↦ mul_nonneg (hφ₀ α) (norm_nonneg _))) hGS.eventuallyLE)
        (correlation_nonneg _ _)
  have hcost (x : ℤ) (hx : x ∈ p.coeff.support) (y : ℤ) (hy : y ∈ p.coeff.support)
      (n : ℕ) (hn : n ∈ A) (j : ℤ) (hj : j ∈ J) (h : x - y = j * n) : cost n j ≤ B * Q := by
    let d := j.natAbs
    have hd : 0 < d := by
      have hn0 : j ≠ 0 := fun hh ↦ hJ (hh ▸ hj)
      exact Int.natAbs_pos.mpr hn0
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp (hA hn)).1
    have hb := support_difference_bound p hspan hx hy
    rw [h, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hb
    have hdn : (d : ℝ) * N ≤ P := (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg d)).trans hb
    have hdX : (d : ℝ) / X ≤ P / (X * N) := by
      rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div,
        mul_left_comm (d : ℝ) X (N : ℝ), mul_div_cancel_left₀ _ hX.ne']
      exact hdn
    have hdX' : (d : ℝ) ≤ X := (div_le_one hX).mp ((hdX.trans hPX).trans (by norm_num))
    obtain ⟨hiψ, hψ₀, hdom, hwin⟩ := hψ d hd hdX'
    have hwin' := integrate_dirichlet_step hU hφ hiψ hψ₀ hdom hN d
      (div_nonneg (Nat.cast_nonneg _) hX.le) (hdX.trans hPX) hB hξ hwin
    have hc : cost n j = ∫ α in U, φ α * ‖dirichletBlock N (d • α)‖ ∂μ := by
      simp only [cost, k, d, norm_block_zsmul_eq_natAbs]
    rw [hc]
    exact hwin'.trans (by dsimp only [Q]; gcongr)
  have hcostsum := correlation_prime_charge p A J hprime hJ cost hD
    (show 0 ≤ B * Q by dsimp [Q]; positivity) hDcount hcost
  apply (le_div_iff₀ (show 0 < 3 * v * N / 4 by positivity)).mpr
  calc
    _ = (3 * v * N / 4) * (∫ α in G, φ α ∂μ) := by ring
    _ ≤ D * (B * Q) := hlocal.trans hcostsum
    _ = _ := by dsimp [Q]; ring

#print axioms integrate_highRows

end
end L15
end GoldbachT12
