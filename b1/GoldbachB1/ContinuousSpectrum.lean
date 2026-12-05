import GoldbachT12.Endpoint.Targets
import GoldbachT12.Endpoint.TypeIClosure
import GoldbachT12.L15.PrimeDivisors
import GoldbachT12.L15.ScaleBudgets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Continuous spectrum bounds with a variable threshold and the corresponding
real sets on the unit interval. -/

open Filter MeasureTheory Set

namespace GoldbachT12.B1

def liftCircleSet (S : Set Torus) : Set ℝ :=
  Set.Ico 0 1 ∩ ((↑) : ℝ → Torus) ⁻¹' S

theorem measurableSet_liftCircleSet {S : Set Torus} (hS : MeasurableSet S) :
    MeasurableSet (liftCircleSet S) :=
  measurableSet_Ico.inter (AddCircle.measurable_mk' hS)

theorem measurePreserving_torusProjection :
    MeasurePreserving ((↑) : ℝ → Torus) (volume.restrict (Set.Ico 0 1)) haar := by
  have hv : (volume : Measure Torus) = haar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [haar]
  rw [← hv, Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc]
  simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0

theorem realMeasure_liftCircleSet {S : Set Torus} (hS : MeasurableSet S) :
    volume.real (liftCircleSet S) = haar.real S := by
  have h := measurePreserving_torusProjection.measureReal_preimage hS.nullMeasurableSet
  rw [Measure.real, Measure.restrict_apply (measurePreserving_torusProjection.measurable hS)] at h
  simpa only [liftCircleSet, Set.inter_comm, Measure.real] using h

theorem integral_liftCircleSet {S : Set Torus} (hS : MeasurableSet S) {f : Torus → ℝ}
    (hf : Measurable f) : (∫ x in liftCircleSet S, f (x : Torus)) = ∫ α in S, f α ∂haar := by
  have h := measurePreserving_torusProjection.restrict_preimage hS
  have he : volume.restrict (liftCircleSet S) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).restrict (((↑) : ℝ → Torus) ⁻¹' S) := by
    rw [Measure.restrict_restrict (measurePreserving_torusProjection.measurable hS)]
    exact congrArg volume.restrict (Set.inter_comm ..)
  rw [he, ← h.map_eq, integral_map h.aemeasurable hf.aestronglyMeasurable]

/-- Integrating over the assigned real chart fibers preserves the integral
on the original circle set. The assignment is used only on that set. -/
theorem liftCircleSet_partition {I K : Type*} [Fintype I] [MeasurableSpace K]
    [MeasurableSingletonClass K] {S : Set Torus} (hS : MeasurableSet S)
    (index : ℝ → K) (hin : Measurable index) (key : I → K) (hk : Function.Injective key)
    (hcover : ∀ x ∈ liftCircleSet S, ∃ i, index x = key i) :
    let U (i : I) := liftCircleSet S ∩ index ⁻¹' {key i}
    (∀ i, MeasurableSet (U i)) ∧ (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = liftCircleSet S ∧
      ∀ {f : Torus → ℝ}, Measurable f → Integrable f haar →
        (∑ i, ∫ x in U i, f (x : Torus)) = ∫ α in S, f α ∂haar := by
  let U (i : I) := liftCircleSet S ∩ index ⁻¹' {key i}
  have hm (i : I) : MeasurableSet (U i) :=
    (measurableSet_liftCircleSet hS).inter (hin (measurableSet_singleton (key i)))
  have hdis : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy ↦ hij (hk ?_)
    exact (show index x = key i from hx.2).symm.trans (show index x = key j from hy.2)
  have hu : (⋃ i, U i) = liftCircleSet S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨i, hi⟩ := hcover x hx
      exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  refine ⟨hm, hdis, hu, ?_⟩
  intro f hf hfi
  have hfi' : IntegrableOn (fun x : ℝ ↦ f (x : Torus)) (Set.Ico 0 1) :=
    measurePreserving_torusProjection.integrable_comp_of_integrable hfi
  rw [← integral_iUnion_fintype hm hdis (fun i ↦ hfi'.mono_set
    (Set.inter_subset_left.trans Set.inter_subset_left)), hu]
  exact integral_liftCircleSet hS hf

theorem measurable_reciprocal_height_square {X : ℕ} (chart : FareyChart X) :
    Measurable (fun α ↦ ((X : ℝ) / chart.height α)^2) :=
  (measurable_const.div (L15.farey_height_measurable chart)).pow_const 2

theorem integrable_reciprocal_height_square {X : ℕ} (chart : FareyChart X) :
    Integrable (fun α ↦ ((X : ℝ) / chart.height α)^2) haar := by
  refine (integrable_const ((X : ℝ)^2)).mono'
    (measurable_reciprocal_height_square chart).aestronglyMeasurable (ae_of_all _ fun α ↦ ?_)
  have h := L15.farey_height_ge_one chart α
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h))
    (div_le_self (Nat.cast_nonneg _) h) 2

/-- A real pointwise bound from the large-side case consumes the same
measure and reciprocal-height budgets as the retained case. -/
theorem largeSide_integral_lift_le {X : ℕ} (hX : 1 ≤ X) (chart : FareyChart X)
    {S : Set Torus} (hS : MeasurableSet S) {a r : ℝ} (hr : 0 ≤ r)
    {F : ℝ → ℂ} (hF : Continuous F)
    (hmu : haar.real S ≤ (X : ℝ) ^ (r / 4 - a))
    (hheight : (∫ α in S, ((X : ℝ) / chart.height α)^2 ∂haar) ≤ (X : ℝ) ^ (1 - r))
    (hpoint : ∀ x ∈ liftCircleSet S, ‖F x‖ ≤ (X : ℝ) ^ (r / 8) *
      ((X : ℝ) ^ ((1 + a) / 2 - r) + (X : ℝ) / chart.height (x : Torus))) :
    (∫ x in liftCircleSet S, ‖F x‖^2) ≤ 4 * (X : ℝ) ^ (1 - 3 * r / 4) := by
  let U := liftCircleSet S
  let x : ℝ := X
  let V := x ^ ((1 + a) / 2 - r)
  let G (y : ℝ) := (x / chart.height (y : Torus))^2
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hU : MeasurableSet U := measurableSet_liftCircleSet hS
  have hsub : U ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans Set.Ico_subset_Icc_self
  have hGiI : IntegrableOn G (Set.Ico 0 1) :=
    measurePreserving_torusProjection.integrable_comp_of_integrable (integrable_reciprocal_height_square chart)
  have hGi : IntegrableOn G U := hGiI.mono_set Set.inter_subset_left
  have hVi : IntegrableOn (fun _ : ℝ ↦ V^2) U := (continuous_const.integrableOn_Icc).mono_set hsub
  have hFi : IntegrableOn (fun y ↦ ‖F y‖^2) U := (hF.norm.pow _).integrableOn_Icc.mono_set hsub
  have hμ : V^2 * volume.real U ≤ x ^ (1 - r) := by
    rw [realMeasure_liftCircleSet hS]
    refine (mul_le_mul_of_nonneg_left hmu (sq_nonneg _)).trans ?_
    dsimp only [V]
    rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hG : (∫ y in U, G y) ≤ x ^ (1 - r) :=
    (integral_liftCircleSet hS (measurable_reciprocal_height_square chart)).le.trans hheight
  have hsq (y : ℝ) (hy : y ∈ U) : ‖F y‖^2 ≤ 2 * x ^ (r / 4) * (V^2 + G y) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpoint y hy) 2).trans ?_
    change (x ^ (r / 8) * (V + x / chart.height (y : Torus)))^2 ≤ _
    rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le,
      show r / 8 * ((2 : ℕ) : ℝ) = r / 4 by push_cast; ring]
    have h := sq_nonneg (V - x / chart.height (y : Torus))
    have ht : (V + x / chart.height (y : Torus))^2 ≤ 2 * (V^2 + G y) := by
      dsimp only [G]
      nlinarith only [h]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∫ y in U, 2 * x ^ (r / 4) * (V^2 + G y) := by
      refine setIntegral_mono_on hFi ?_ hU hsq
      change Integrable (fun y : ℝ ↦ 2 * x ^ (r / 4) * (V^2 + G y)) (volume.restrict U)
      simpa only [Pi.add_apply] using (hVi.add hGi).const_mul (2 * x ^ (r / 4))
    _ = 2 * x ^ (r / 4) * (V^2 * volume.real U + ∫ y in U, G y) := by
      rw [integral_const_mul, integral_add hVi hGi, setIntegral_const, smul_eq_mul, mul_comm (volume.real U)]
    _ ≤ 2 * x ^ (r / 4) * (x ^ (1 - r) + x ^ (1 - r)) :=
      mul_le_mul_of_nonneg_left (add_le_add hμ hG) (by positivity)
    _ = _ := by
      rw [← two_mul (x ^ (1 - r))]
      calc
        _ = 4 * (x ^ (r / 4) * x ^ (1 - r)) := by ring
        _ = _ := by rw [← Real.rpow_add hx₀]; congr 2; ring

/-- The two budgets used in the retained-shell estimate, simultaneously for
every probability law and threshold in the stated range. -/
theorem probability_spectrum_budgets {a ρ r s : ℝ} (hr : 0 < r)
    (ha : 2 * r ≤ a) (hρ : 2 * r ≤ ρ) (hs : s ≤ r / 4) :
    ∀ᶠ X : ℕ in atTop, ∀ (chart : WideFareyChart X) (p : ProbabilityWeight) {η : ℝ},
      0 < η → p.HasSpanAtMost ((X : ℝ) ^ 2) → p.squareMass ≤ (X : ℝ) ^ (-a) →
      (η ^ 2)⁻¹ ≤ (X : ℝ) ^ s →
      haar.real (S' p η ρ chart.toFareyChart) ≤ (X : ℝ) ^ (r / 4 - a) ∧
      (∫ α in S' p η ρ chart.toFareyChart, ((X : ℝ) / chart.height α) ^ 2 ∂haar) ≤
        (X : ℝ) ^ (1 - r) := by
  obtain ⟨D, hD, hdiv⟩ := L15.divisor_count_subpower (r / 8) (by positivity)
  have hlog := logScale_power_bound (r := 2) (e := r / 4) (η := (576 * (1 + D))⁻¹)
    (by norm_num) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hlog] with X hX hL
  intro chart p η hη hspan hmass hηpow
  have hX' : 1 ≤ X := by omega
  let x : ℝ := X
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hX'
  have hx₀ := zero_lt_one.trans_le hx
  have hmass₀ : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmass' : (η ^ 2)⁻¹ * p.squareMass ≤ x ^ (s - a) := by
    refine (mul_le_mul hηpow hmass hmass₀ (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx₀, sub_eq_add_neg]
  have hmeasure := Endpoint.probabilitySpectrum_measureReal_le p hη
    (L15.measurableSet_upper_spectrum p η ρ chart.toFareyChart) (fun _ hmem ↦ hmem.1)
  refine ⟨(hmeasure.trans hmass').trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)), ?_⟩
  have hpairs : ∀ i ∈ p.coeff.support, ∀ j ∈ p.coeff.support, i ≠ j →
      ((i - j).natAbs.divisors.card : ℝ) ≤ D * x ^ (r / 4) := by
    intro i hi j hj hij
    have hn := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hij)
    refine (hdiv _ hn).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    calc
      _ ≤ (x ^ (2 : ℝ)) ^ (r / 8) := by
        rw [Real.rpow_two]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (L15.support_difference_bound p hspan hi hj) (by positivity)
      _ = x ^ (r / 4) := by rw [← Real.rpow_mul hx₀.le]; congr 1; ring
  have hdyad : (Nat.log 2 (3 * X) : ℝ) + 1 ≤ 6 * logScale X := by
    have hx3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    have h3X : ((3 * X : ℕ) : ℝ) ≤ (X : ℝ)^2 := by push_cast; nlinarith
    exact (add_le_add_left (by exact_mod_cast Nat.log_le_clog 2 (3 * X) :
      (Nat.log 2 (3 * X) : ℝ) ≤ (Nat.clog 2 (3 * X) : ℝ)) 1).trans
      (L15.clog_le_logScale hX' (by omega) h3X)
  have hdyad' : 16 * ((Nat.log 2 (3 * X) : ℝ) + 1)^2 ≤ 576 * logScale X^2 := by
    calc
      _ ≤ 16 * (6 * logScale X)^2 := by gcongr
      _ = _ := by ring
  have hcore : (η ^ 2)⁻¹ * x * (p.squareMass + D * x ^ (r / 4) / x ^ ρ) ≤
      (1 + D) * x ^ (1 - 5 * r / 4) := by
    have hfirst : x * ((η ^ 2)⁻¹ * p.squareMass) ≤ x ^ (1 - 5 * r / 4) := by
      refine (mul_le_mul_of_nonneg_left hmass' hx₀.le).trans ?_
      calc
        _ = x ^ (1 + (s - a)) := by rw [Real.rpow_add hx₀, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hsecond : (η ^ 2)⁻¹ * (x * (D * x ^ (r / 4) / x ^ ρ)) ≤ D * x ^ (1 - 5 * r / 4) := by
      refine (mul_le_mul_of_nonneg_right hηpow (by positivity)).trans ?_
      calc
        _ = D * (x ^ (1 : ℝ) * x ^ s * (x ^ (r / 4) / x ^ ρ)) := by rw [Real.rpow_one]; ring
        _ = D * x ^ (1 + s + r / 4 - ρ) := by
          rw [← Real.rpow_sub hx₀, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]; congr 2; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hD.le
    rw [show (η ^ 2)⁻¹ * x * (p.squareMass + D * x ^ (r / 4) / x ^ ρ) =
      x * ((η ^ 2)⁻¹ * p.squareMass) + (η ^ 2)⁻¹ * (x * (D * x ^ (r / 4) / x ^ ρ)) by ring,
      add_mul, one_mul]
    exact add_le_add hfirst hsecond
  rw [Real.rpow_two] at hL
  have hlog' : (576 * (1 + D)) * logScale X ^ 2 ≤ x ^ (r / 4) :=
    (le_inv_mul_iff₀ (by positivity : 0 < 576 * (1 + D))).mp hL
  calc
    _ ≤ 16 * ((Nat.log 2 (3 * X) : ℝ) + 1)^2 *
        ((η ^ 2)⁻¹ * x * (p.squareMass + D * x ^ (r / 4) / x ^ ρ)) := by
      simpa only [mul_assoc] using L15.integral_farey_envelope hX' chart p (ρ := ρ) hη (by positivity) hpairs
    _ ≤ (576 * logScale X ^ 2) * ((1 + D) * x ^ (1 - 5 * r / 4)) :=
      mul_le_mul hdyad' hcore (by positivity) (by positivity)
    _ = ((576 * (1 + D)) * logScale X ^ 2) * x ^ (1 - 5 * r / 4) := by ring
    _ ≤ x ^ (r / 4) * x ^ (1 - 5 * r / 4) := mul_le_mul_of_nonneg_right hlog' (by positivity)
    _ = x ^ (1 - r) := by rw [← Real.rpow_add hx₀]; congr 1; ring

theorem set_spectrum_budgets {a ρ r s : ℝ} (hr : 0 < r)
    (ha : 2 * r ≤ a) (hρ : 2 * r ≤ ρ) (hs : s ≤ r / 4) :
    ∀ᶠ X : ℕ in atTop, ∀ (chart : WideFareyChart X) (A : Finset ℤ) {η : ℝ},
      0 < η → (↑A : Set ℤ) ⊆ Set.Icc (X : ℤ) (2 * X) → (X : ℝ) ^ a ≤ (A.card : ℝ) →
      (η ^ 2)⁻¹ ≤ (X : ℝ) ^ s →
      let U := {α | (X : ℝ) ^ ρ ≤ chart.height α} ∩ setSpectrum A η
      haar.real U ≤ (X : ℝ) ^ (r / 4 - a) ∧
      (∫ α in U, ((X : ℝ) / chart.height α) ^ 2 ∂haar) ≤ (X : ℝ) ^ (1 - r) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), probability_spectrum_budgets hr ha hρ hs] with X hX hb
  intro chart A η hη hA hsize hηpow
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hcard : (0 : ℝ) < A.card := (Real.rpow_pos_of_pos hx₀ _).trans_le hsize
  have hne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
  let p := Endpoint.tupleProbability hne 1
  have hspan : p.HasSpanAtMost (X : ℝ) := by
    have H := Endpoint.tupleProbability_span hne 1 (a := (X : ℤ)) (D := (X : ℝ)) (fun n hn ↦ ?_)
    · simpa only [Nat.cast_one, one_mul] using H
    · obtain ⟨hl, hu⟩ := hA hn
      exact ⟨hl, by exact_mod_cast (show n - (X : ℤ) ≤ X by omega)⟩
  have hspan' : p.HasSpanAtMost ((X : ℝ)^2) := by
    obtain ⟨m, hm⟩ := hspan
    refine ⟨m, fun n hn ↦ (hm n hn).imp id (fun h ↦ h.trans ?_)⟩
    rw [pow_two]
    exact le_mul_of_one_le_right hx₀.le hx
  have hmass : p.squareMass = (A.card : ℝ)⁻¹ := by
    rw [Endpoint.tupleProbability_squareMass hne, Endpoint.additiveEnergy_one]
    norm_num
    field_simp
  have hmass' : p.squareMass ≤ (X : ℝ)^(-a) := by
    rw [hmass, Real.rpow_neg hx₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx₀ _) hsize
  have hspec : S p η = setSpectrum A η := by
    simpa only [pow_one] using Endpoint.tupleProbability_spectrum hne one_pos hη.le
  simpa only [S', hspec, Set.inter_comm] using hb chart p hη hspan' hmass' hηpow

/-- The fixed losses in L20's threshold and the prefix threshold are paid
by the same strict reserve, with the large-X threshold independent of η. -/
theorem scaled_spectrum_threshold {d C s r : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hs : 2 * s < r) :
    ∀ᶠ X : ℕ in atTop, ∀ {η : ℝ}, 0 < η → η⁻¹ ≤ (X : ℝ)^s * logScale X^C →
      ((η / d)^2)⁻¹ ≤ (X : ℝ)^r := by
  have hlog := logScale_power_bound (r := 2 * C) (e := r - 2 * s) (η := (d^2)⁻¹)
    (by positivity) (sub_pos.mpr hs) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog] with X hX hl
  intro η hη hηlo
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ logScale X := zero_le_one.trans (logScale_one_le hX)
  have hlog' : d^2 * logScale X^(2 * C) ≤ (X : ℝ)^(r - 2 * s) :=
    (le_inv_mul_iff₀ (sq_pos_of_pos hd)).mp hl
  calc
    _ = d^2 * (η⁻¹)^2 := by rw [div_pow, inv_div, div_eq_mul_inv, inv_pow]
    _ ≤ d^2 * ((X : ℝ)^s * logScale X^C)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hη.le) hηlo 2) (sq_nonneg _)
    _ = (d^2 * logScale X^(2 * C)) * (X : ℝ)^(2 * s) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hL]
      push_cast
      rw [mul_comm s, mul_comm C]
      ring
    _ ≤ (X : ℝ)^(r - 2 * s) * (X : ℝ)^(2 * s) := mul_le_mul_of_nonneg_right hlog' (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

#print axioms measurePreserving_torusProjection
#print axioms integral_liftCircleSet
#print axioms liftCircleSet_partition
#print axioms largeSide_integral_lift_le
#print axioms probability_spectrum_budgets
#print axioms set_spectrum_budgets
#print axioms scaled_spectrum_threshold

end GoldbachT12.B1
