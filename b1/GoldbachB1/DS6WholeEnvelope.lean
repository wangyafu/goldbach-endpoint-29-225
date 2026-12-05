import GoldbachB1.DS6WholeStep
import GoldbachB1.DrollModel
import GoldbachB1.FareyHeightAlignment

/-! The atom cancels between the two actual centered DS6 transforms. -/

open Filter Finset Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open L15 L16

noncomputable section

private theorem cast_unitModel_eq_unitDensity (d n : ℕ) :
    (unitModel d n : ℂ) = unitDensity d n := by
  simp only [unitModel, unitDensity, apply_ite, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_zero]
  split_ifs <;> rfl

theorem signedCentered_sub_step_eq_modelFourier (b : Branch) (p : SRParams) (X d : ℕ) (α : Torus) :
    signedCenteredTransform b p X α - signedStepTransform b X d α =
      (b.coefficient : ℂ) * modelFourier (Y X)
        (fun n ↦ b.profile X n * (unitModel d n - ramanujanModel (srR₀ X p) n)) α := by
  have hI : Ioc 0 (Y X) = Icc 1 (Y X) := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold signedCenteredTransform signedStepTransform finiteTransform modelFourier
  rw [← sum_sub_distrib, hI, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [Branch.center, if_pos hn, signedStepWeight, dsWC, ← cast_unitModel_eq_unitDensity,
    ← ramanujanModel_eq_modelR]
  push_cast
  ring

private theorem eventually_modelCutoff_range (p : SRParams) (hp : srNu p = 1 / 30) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ srR₀ X p ∧ 2 * srR₀ X p ≤ Nat.sqrt X := by
  filter_upwards [eventually_farey_heightMargin (by norm_num : (0 : ℝ) ≤ 1 / 30) (by norm_num)] with X hX
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  rw [srR₀, hp]
  have hpow := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 30)
  have hfloor := Nat.floor_le (zero_le_one.trans hpow)
  refine ⟨Nat.le_floor (by simpa only [x, Nat.cast_one] using hpow), ?_⟩
  change 2 * ⌊(X : ℝ) ^ (1 / 30 : ℝ)⌋₊ ≤ Nat.sqrt X
  have h := (mul_le_mul_of_nonneg_left hfloor (by norm_num : (0 : ℝ) ≤ 2)).trans hX.2.2.le
  exact_mod_cast h

theorem branch_signedStep_envelope (b : Branch) (p : SRParams) (hp : srNu p = 1 / 30)
    (hReg : DS5Plan.ProfileRegular b.profile) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (chart : NarrowFareyChart X) (d : ℕ),
      0 < d → d ≤ X → ∀ α : Torus,
        ‖signedCenteredTransform b p X α - signedStepTransform b X d α‖ ≤
          amplitudeEnvelope chart.toFareyChart C e α := by
  obtain ⟨C, hC, X₀, hX₀, hprofile⟩ := hReg
  obtain ⟨K, hK, henvelope⟩ := upstream_drollModelInputs.stepCenterEnvelope e he
  let J := 1 + |b.coefficient| * K * (2 * C)
  refine ⟨J, by dsimp only [J]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_modelCutoff_range p hp] with X hX hcut
  intro chart d hd hdX α
  obtain ⟨hpoint, hvar⟩ := hprofile X hX
  have hY : Y X ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by unfold Y; omega, le_rfl⟩
  have hBV : profileBV (Y X) (b.profile X) ≤ 2 * C := by
    unfold profileBV
    rw [abs_of_nonneg (hpoint (Y X) hY).1]
    have hv : (∑ n ∈ Ico 1 (Y X), |b.profile X (n + 1) - b.profile X n|) ≤ C := by
      exact (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun _ _ _ ↦ abs_nonneg _)).trans hvar
    linarith only [(hpoint (Y X) hY).2, hv]
  have h := henvelope X (srR₀ X p) d chart (b.profile X) α (hX₀.trans hX) hcut.1 hcut.2 hd hdX
  have hheight : 0 < chart.height α := zero_lt_one.trans_le (farey_height_ge_one chart.toFareyChart α)
  let A : ℝ := (X : ℝ) ^ e * ((X : ℝ) / chart.height α)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  rw [signedCentered_sub_step_eq_modelFourier, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |b.coefficient| * (K * profileBV (Y X) (b.profile X) * A) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact h.trans_eq (by dsimp only [A, Y]; ring)
    _ = (|b.coefficient| * K * profileBV (Y X) (b.profile X)) * A := by ring
    _ ≤ J * A := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hBV (by positivity)).trans (le_add_of_nonneg_left zero_le_one)) hA
    _ = _ := by unfold amplitudeEnvelope; dsimp only [A]; ring

theorem compact225_clipped_stepEnvelope (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : SRParams) (hp : srNu p = 1 / 30)
    (i : Goldbach.DS6.Finite.compact225.GuardedIndex) {e : ℝ} (he : 0 < e) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (chart : NarrowFareyChart X) (d : ℕ),
      0 < d → d ≤ X → ∀ α : Torus,
        ‖signedCenteredTransform (W.branches ρ i) p X α - signedStepTransform (W.branches ρ i) X d α‖ ≤
          amplitudeEnvelope chart.toFareyChart C e α := by
  let hc := Goldbach.DS6.Finite.compact225_certificate
  refine branch_signedStep_envelope _ p hp ?_ he
  cases i <;> exact (guarded_wholeInputs H hc W.mesh_pos W.leftBound W.rightBound _).1

#print axioms signedCentered_sub_step_eq_modelFourier
#print axioms compact225_clipped_stepEnvelope

end

end GoldbachT12.B1
