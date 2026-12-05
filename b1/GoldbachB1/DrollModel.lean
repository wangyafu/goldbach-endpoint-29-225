import GoldbachB1.UnitModel
import Goldbach.PowerSavingElementary

/-! Construction of the Droll inputs for the local continuous models. -/

namespace GoldbachT12.B1

private theorem logScale_cube_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ X : ℕ, 3 ≤ X →
      logScale X ^ 3 ≤ M * (X : ℝ) ^ ε := by
  obtain ⟨T, hT, hbudget⟩ := Goldbach.ps_log_budget_of 1 ε 3 hε
  have hM : 1 ≤ logScale T ^ 3 := one_le_pow₀ (logScale_one_le (by omega : 1 ≤ T))
  refine ⟨logScale T ^ 3, zero_lt_one.trans_le hM, fun X hX ↦ ?_⟩
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  by_cases hXT : T ≤ X
  · have h : logScale X ^ 3 ≤ (X : ℝ) ^ ε := by
      simpa only [abs_one, one_mul, Goldbach.x, Goldbach.L, logScale] using hbudget X hXT
    exact h.trans (le_mul_of_one_le_left (by positivity) hM)
  · have h' : (X : ℝ) ≤ T := by exact_mod_cast (le_of_not_ge hXT)
    have hlog : logScale X ≤ logScale T := by
      unfold logScale
      exact add_le_add_right (Real.log_le_log (by positivity : 0 < 2 * (X : ℝ))
        (mul_le_mul_of_nonneg_left h' (by norm_num))) 1
    exact (pow_le_pow_left₀ (zero_le_one.trans (logScale_one_le (by omega : 1 ≤ X))) hlog 3).trans
      (le_mul_of_one_le_right (zero_le_one.trans hM) (Real.one_le_rpow hx hε.le))

theorem droll_step_center_envelope (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X R d : ℕ) (chart : NarrowFareyChart X) (ρ : ℕ → ℝ) (α : Torus),
        3 ≤ X → 1 ≤ R → 2 * R ≤ Nat.sqrt X → 1 ≤ d → d ≤ X →
        ‖modelFourier (2 * X) (fun n ↦ ρ n * (unitModel d n - ramanujanModel R n)) α‖ ≤
          K * profileBV (2 * X) ρ * (X : ℝ) ^ ε * X / chart.toFareyChart.height α := by
  obtain ⟨Ku, hKu, hunit⟩ := unitModel_prefix_narrow ε hε
  obtain ⟨Kr, hKr, hramanujan⟩ := droll_model_prefix_bound
  obtain ⟨M, hM, hlog⟩ := logScale_cube_le_rpow ε hε
  refine ⟨Ku + Kr * M, by positivity, fun X R d chart ρ α hX hR hRarc hd hdX ↦ ?_⟩
  let B := chart.toFareyChart.height α
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr (chart.denominator_pos α)) (by positivity)
  have hratio : 0 ≤ (X : ℝ) / B := by positivity
  have hprefix : ∀ n ∈ Finset.Icc 1 (2 * X),
      ‖modelFourier n (fun j ↦ unitModel d j - ramanujanModel R j) α‖ ≤
        (Ku + Kr * M) * (X : ℝ) ^ ε * ((X : ℝ) / B) := by
    intro n hn
    have hn₂ := (Finset.mem_Icc.mp hn).2
    have hu := hunit X n d chart α hX hn₂ hd hdX
    have hr := hramanujan X n R chart α (by omega) hn₂ hR hRarc
    have hr' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hlog X hX) hKr.le) hratio
    have he : modelFourier n (fun j ↦ unitModel d j - ramanujanModel R j) α =
        modelFourier n (unitModel d) α - modelFourier n (ramanujanModel R) α := by
      simp only [modelFourier, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [he]
    calc
      _ ≤ ‖modelFourier n (unitModel d) α‖ + ‖modelFourier n (ramanujanModel R) α‖ :=
        norm_sub_le _ _
      _ ≤ Ku * (X : ℝ) ^ ε * ((X : ℝ) / B) + Kr * (M * (X : ℝ) ^ ε) * ((X : ℝ) / B) :=
        add_le_add hu (hr.trans hr')
      _ = _ := by ring
  refine (modelFourier_mul_profile_bound (2 * X) ρ
    (fun n ↦ unitModel d n - ramanujanModel R n) α (by omega) hprefix).trans_eq ?_
  change profileBV (2*X) ρ * ((Ku+Kr*M)*(X:ℝ)^ε*((X:ℝ)/B)) =
    (Ku+Kr*M)*profileBV (2*X) ρ*(X:ℝ)^ε*X/B
  ring

theorem upstream_drollModelInputs : DrollModelInputs where
  singularSeriesLower := upstream_singularSeriesLower
  modelSecondMoment := upstream_modelSecondMoment
  majorArc := upstream_modelMajorArc
  stepCenterEnvelope := droll_step_center_envelope

#print axioms droll_step_center_envelope
#print axioms upstream_drollModelInputs

end GoldbachT12.B1
