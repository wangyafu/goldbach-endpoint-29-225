import GoldbachT12.L15.FareyArcs
import Mathlib.Data.Nat.Log

/-! The large-spectrum Farey envelope, with dyadic denominator and height shells. -/

open Filter MeasureTheory
open scoped BigOperators

namespace GoldbachT12
namespace L15

noncomputable section

theorem integral_finset_cover_le {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    {U : Set T} (hU : MeasurableSet U) {f : T → ℝ} (hf : Integrable f μ) (h₀ : ∀ x, 0 ≤ f x)
    (I : Finset ι) (A : ι → Set T) (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hcover : ∀ x ∈ U, ∃ i ∈ I, x ∈ A i) :
    ∫ x in U, f x ∂μ ≤ ∑ i ∈ I, ∫ x in A i, f x ∂μ := by
  classical
  let g (i : ι) := (A i).indicator f
  have hg (i : ι) (hi : i ∈ I) : Integrable (g i) μ := hf.indicator (hA i hi)
  have hg₀ (i : ι) (x : T) : 0 ≤ g i x := by
    by_cases hx : x ∈ A i
    · simpa only [g, Set.indicator_of_mem hx] using h₀ x
    · simp [g, Set.indicator_of_notMem hx]
  calc
    _ ≤ ∫ x in U, (∑ i ∈ I, g i x) ∂μ := by
      refine setIntegral_mono_on hf.integrableOn
        (integrable_finsetSum _ (fun i hi ↦ (hg i hi).integrableOn)) hU fun x hx ↦ ?_
      obtain ⟨i, hi, hix⟩ := hcover x hx
      have hh := Finset.single_le_sum (fun j (_ : j ∈ I) ↦ hg₀ j x) hi
      simpa only [g, Set.indicator_of_mem hix] using hh
    _ ≤ ∫ x, (∑ i ∈ I, g i x) ∂μ := setIntegral_le_integral
      (integrable_finsetSum _ hg) (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦ hg₀ i x)
    _ = _ := by
      rw [integral_finsetSum _ hg]
      exact Finset.sum_congr rfl fun i hi ↦ integral_indicator (hA i hi)

theorem farey_height_measurable {X : ℕ} (chart : FareyChart X) : Measurable chart.height := by
  have h : Measurable (fun q : ℕ ↦ (q : ℝ)) := measurable_of_countable _
  exact (h.comp chart.denominator_measurable).mul (measurable_const.add
    (measurable_const.mul (continuous_abs.measurable.comp chart.offset_measurable)))

theorem measurableSet_probability_spectrum (p : ProbabilityWeight) (σ : ℝ) : MeasurableSet (S p σ) :=
  (isClosed_le continuous_const (continuous_probability_fourier p).norm).measurableSet

theorem measurableSet_upper_spectrum {X : ℕ} (p : ProbabilityWeight) (σ ρ : ℝ)
    (chart : FareyChart X) : MeasurableSet (S' p σ ρ chart) :=
  (measurableSet_probability_spectrum p σ).inter (measurableSet_le measurable_const (farey_height_measurable chart))

theorem farey_height_ge_denominator {X : ℕ} (chart : FareyChart X) (α : Torus) :
    (chart.denominator α : ℝ) ≤ chart.height α := by
  unfold FareyChart.height
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem farey_height_ge_one {X : ℕ} (chart : FareyChart X) (α : Torus) : 1 ≤ chart.height α :=
  (show (1 : ℝ) ≤ (chart.denominator α : ℝ) by exact_mod_cast chart.denominator_pos α).trans
    (farey_height_ge_denominator chart α)

theorem wide_farey_height_le {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X) (α : Torus) :
    chart.toFareyChart.height α ≤ 3 * (X : ℝ) := by
  have hq : 0 < (chart.denominator α : ℝ) := by exact_mod_cast chart.denominator_pos α
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hsq : 1 ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hX₁)
  have hqX : (chart.denominator α : ℝ) ≤ X := by
    exact_mod_cast (chart.denominator_le α).trans (Nat.sqrt_le_self X)
  have hoff := (le_div_iff₀ (by positivity : 0 < (chart.denominator α : ℝ) * Real.sqrt X)).mp (chart.offset_le α)
  have hnorm : (chart.denominator α : ℝ) * |chart.offset α| ≤ 2 := calc
    _ ≤ (chart.denominator α : ℝ) * |chart.offset α| * Real.sqrt X :=
      le_mul_of_one_le_right (by positivity) hsq
    _ ≤ _ := by nlinarith only [hoff]
  unfold FareyChart.height
  nlinarith only [hqX, mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (α := ℝ) X)]

private theorem farey_shell_fourier {X Q : ℕ} (hX : 0 < X) (hQ : 0 < Q) (chart : FareyChart X)
    (p : ProbabilityWeight) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D)
    {V : Set Torus} (hV : MeasurableSet V)
    (hden : ∀ α ∈ V, chart.denominator α ∈ Finset.Ico Q (2 * Q))
    (hheight : ∀ α ∈ V, chart.height α ≤ H) :
    ∫ α in V, ‖p.fourier α‖^2 ∂haar ≤ 4 * H / X * ((Q : ℝ) * p.squareMass + D) := by
  let I := Finset.Ico Q (2 * Q)
  let w := H / ((Q : ℝ) * X)
  let arcs (qb : (_ : ℕ) × ℕ) := centeredArc (rationalPoint qb.2 qb.1) w
  let f (α : Torus) := ‖p.fourier α‖^2
  let R := Set.Icc (-w) w
  have hf : Continuous f := (continuous_probability_fourier p).norm.pow 2
  have hA (qb : (_ : ℕ) × ℕ) : MeasurableSet (arcs qb) := measurableSet_centeredArc _ _
  have hcover (α : Torus) (hα : α ∈ V) : ∃ qb ∈ I.sigma (fun q ↦ Finset.range q), α ∈ arcs qb := by
    obtain ⟨q, hq, b, hb, ha⟩ := chart_arc_mem hX hQ chart α (hden α hα) (hheight α hα)
    exact ⟨⟨q,b⟩, Finset.mem_sigma.mpr ⟨hq,hb⟩, ha⟩
  let off (q b : ℕ) (t : ℝ) := f (rationalPoint b q + (t : Torus))
  have hoff (q b : ℕ) : IntegrableOn (off q b) R volume :=
    (hf.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ)))).continuousOn.integrableOn_compact isCompact_Icc
  have hint : IntegrableOn (fun t ↦ ∑ q ∈ I, ∑ b ∈ Finset.range q, off q b t) R volume :=
    integrable_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun b _ ↦ hoff q b))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ ≤ ∑ qb ∈ I.sigma (fun q ↦ Finset.range q), ∫ α in arcs qb, f α ∂haar :=
      integral_finset_cover_le hV (integrable_of_continuous_compact hf) (fun _ ↦ sq_nonneg _) _ arcs
        (fun qb _ ↦ hA qb) hcover
    _ ≤ ∑ qb ∈ I.sigma (fun q ↦ Finset.range q), ∫ t in R, off qb.1 qb.2 t :=
      Finset.sum_le_sum fun qb _ ↦ integral_centeredArc_le _ _ hf (fun _ ↦ sq_nonneg _)
    _ = ∫ t in R, ∑ q ∈ I, ∑ b ∈ Finset.range q, off q b t := by
      rw [Finset.sum_sigma, integral_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun b _ ↦ hoff q b))]
      exact Finset.sum_congr rfl fun q _ ↦ (integral_finsetSum _ (fun b _ ↦ hoff q b)).symm
    _ ≤ ∫ _t in R, 2 * (Q : ℝ)^2 * p.squareMass + 2 * Q * D :=
      setIntegral_mono_on hint (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc (fun t _ ↦ rational_samples_square_le p hQ (t : Torus) hD hdiv)
    _ = _ := by
      have hs : 0 ≤ w - -w := by linarith
      simp only [integral_const, R, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal hs, smul_eq_mul, w]
      field_simp
      ring

private def heightShell {X : ℕ} (chart : FareyChart X) (i j : ℕ) : Set Torus :=
  {α | chart.denominator α ∈ Finset.Ico (2^j) (2 * 2^j)} ∩
  {α | (2 : ℝ)^i ≤ chart.height α ∧ chart.height α < 2 * (2 : ℝ)^i}

private theorem heightShell_measurable {X : ℕ} (chart : FareyChart X) (i j : ℕ) :
    MeasurableSet (heightShell chart i j) := by
  refine (chart.denominator_measurable (Finset.finite_toSet _).measurableSet).inter ?_
  exact (measurableSet_le measurable_const (farey_height_measurable chart)).inter
    (measurableSet_lt (farey_height_measurable chart) measurable_const)

private theorem nat_dyad_mem {n : ℕ} (hn : 0 < n) : n ∈ Finset.Ico (2^Nat.log 2 n) (2 * 2^Nat.log 2 n) := by
  refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn.ne', ?_⟩
  simpa only [pow_succ, Nat.mul_comm 2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

private theorem real_dyad_mem {b : ℝ} (hb : 1 ≤ b) :
    (2 : ℝ)^Nat.log 2 ⌊b⌋₊ ≤ b ∧ b < 2 * (2 : ℝ)^Nat.log 2 ⌊b⌋₊ := by
  have hb' : 0 < ⌊b⌋₊ := Nat.floor_pos.mpr hb
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (nat_dyad_mem hb')
  refine ⟨(by exact_mod_cast hlo : (2 : ℝ)^Nat.log 2 ⌊b⌋₊ ≤ (⌊b⌋₊ : ℝ)).trans
    (Nat.floor_le (by linarith)), ?_⟩
  exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ b)).mp hhi

/-- L15 (1) with an explicit dyadic count and a uniform divisor budget. -/
theorem integral_farey_envelope {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D) :
    ∫ α in S' p σ ρ chart.toFareyChart, ((X : ℝ) / chart.toFareyChart.height α)^2 ∂haar ≤
      16 * (Nat.log 2 (3 * X) + 1 : ℝ)^2 * (σ^2)⁻¹ * X * (p.squareMass + D / (X : ℝ)^ρ) := by
  classical
  let c := chart.toFareyChart
  let U := S' p σ ρ c
  let I := Finset.range (Nat.log 2 (3 * X) + 1)
  let G (α : Torus) : ℝ := ((X : ℝ) / c.height α)^2
  let A (ij : ℕ × ℕ) := U ∩ heightShell c ij.1 ij.2
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hU : MeasurableSet U := measurableSet_upper_spectrum p σ ρ c
  have hA (ij : ℕ × ℕ) : MeasurableSet (A ij) := hU.inter (heightShell_measurable c _ _)
  have hmass : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG₀ (α : Torus) : 0 ≤ G α := sq_nonneg _
  have hGint : Integrable G haar := by
    apply (integrable_const ((X : ℝ)^2)).mono'
      ((measurable_const.div (farey_height_measurable c)).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall fun α ↦ ?_
    change ‖G α‖ ≤ (X : ℝ)^2
    rw [Real.norm_of_nonneg (hG₀ α)]
    exact pow_le_pow_left₀ (div_nonneg hX'.le (zero_le_one.trans (farey_height_ge_one c α)))
      (div_le_self hX'.le (farey_height_ge_one c α)) 2
  have hcover (α : Torus) (hα : α ∈ U) : ∃ ij ∈ I.product I, α ∈ A ij := by
    let i := Nat.log 2 ⌊c.height α⌋₊
    let j := Nat.log 2 (c.denominator α)
    have hi : i ≤ Nat.log 2 (3 * X) := Nat.log_mono_right (Nat.floor_le_of_le (by
      exact_mod_cast wide_farey_height_le hX chart α))
    have hj0 : c.denominator α ≤ 3 * X := (c.denominator_le α).trans ((Nat.sqrt_le_self X).trans (by omega))
    have hj : j ≤ Nat.log 2 (3 * X) := Nat.log_mono_right hj0
    exact ⟨(i,j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, hα, nat_dyad_mem (c.denominator_pos α),
        real_dyad_mem (farey_height_ge_one c α)⟩
  let C : ℝ := 16 * (σ^2)⁻¹ * X * (p.squareMass + D / (X : ℝ)^ρ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hshell (ij : ℕ × ℕ) : ∫ α in A ij, G α ∂haar ≤ C := by
    by_cases hne : (A ij).Nonempty
    · obtain ⟨α₀,hα₀⟩ := hne
      let H := (2 : ℝ)^ij.1
      let Q : ℕ := 2^ij.2
      let b : ℝ := (σ^2)⁻¹ * ((X : ℝ) / H)^2
      have hHp : 0 < H := by dsimp [H]; positivity
      have hQp : 0 < Q := by dsimp [Q]; positivity
      have hQH : (Q : ℝ) ≤ 2 * H := calc
        _ ≤ (c.denominator α₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hα₀.2.1).1
        _ ≤ c.height α₀ := farey_height_ge_denominator c α₀
        _ ≤ _ := hα₀.2.2.2.le
      have hρ : (X : ℝ)^ρ ≤ 2 * H := hα₀.1.2.trans hα₀.2.2.2.le
      have hGdom (α : Torus) (hα : α ∈ A ij) : G α ≤ b * ‖p.fourier α‖^2 := by
        have hL : σ ≤ ‖p.fourier α‖ := hα.1.1
        have hLp := pow_le_pow_left₀ hσ.le hL 2
        have h₁ : ((X : ℝ) / c.height α)^2 ≤ ((X : ℝ) / H)^2 := by
          exact pow_le_pow_left₀ (div_nonneg hX'.le ((farey_height_ge_one c α).trans' zero_le_one))
            (div_le_div_of_nonneg_left hX'.le hHp hα.2.2.1) 2
        have h₂ : (1 : ℝ) ≤ (σ^2)⁻¹ * ‖p.fourier α‖^2 := by
          rw [inv_mul_eq_div, one_le_div (by positivity)]
          exact hLp
        dsimp [G, b]
        refine h₁.trans ?_
        calc
          _ ≤ ((X : ℝ) / H)^2 * ((σ^2)⁻¹ * ‖p.fourier α‖^2) :=
            le_mul_of_one_le_right (sq_nonneg _) h₂
          _ = _ := by ring
      have hpow : 0 < (X : ℝ)^ρ := Real.rpow_pos_of_pos hX' _
      calc
        _ ≤ ∫ α in A ij, b * ‖p.fourier α‖^2 ∂haar :=
          setIntegral_mono_on hGint.integrableOn (integrable_of_continuous_compact
            (continuous_const.mul ((continuous_probability_fourier p).norm.pow 2))) (hA ij) hGdom
        _ ≤ b * (4 * (2 * H) / X * ((Q : ℝ) * p.squareMass + D)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (farey_shell_fourier (by omega) hQp c p (by positivity) hD hdiv
            (hA ij) (fun α hα ↦ hα.2.1) (fun α hα ↦ hα.2.2.2.le)) (by dsimp [b]; positivity)
        _ = 8 * (σ^2)⁻¹ * X * ((Q : ℝ) / H * p.squareMass + D / H) := by
          dsimp only [b]
          field_simp
          ring
        _ ≤ C := by
          have hratio : (Q : ℝ) / H ≤ 2 := (div_le_iff₀ hHp).mpr hQH
          have hratio' : D / H ≤ 2 * (D / (X : ℝ)^ρ) := by
            rw [← mul_div_assoc, div_le_div_iff₀ hHp hpow]
            nlinarith only [mul_le_mul_of_nonneg_left hρ hD]
          have hsum := add_le_add (mul_le_mul_of_nonneg_right hratio hmass) hratio'
          dsimp [C]
          have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8 * (σ^2)⁻¹ * X by positivity)
          nlinarith only [hm]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, setIntegral_empty]
      exact hC
  calc
    _ ≤ ∑ ij ∈ I.product I, ∫ α in A ij, G α ∂haar :=
      integral_finset_cover_le hU hGint hG₀ _ A (fun ij _ ↦ hA ij) hcover
    _ ≤ ∑ _ij ∈ I.product I, C := Finset.sum_le_sum fun ij _ ↦ hshell ij
    _ = _ := by
      have hc : (I.product I).card = I.card * I.card := Finset.card_product I I
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      simp only [I, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, C]
      ring

#print axioms integral_farey_envelope

end
end L15
end GoldbachT12
