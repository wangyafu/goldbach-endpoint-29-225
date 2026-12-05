import GoldbachB1.UpstreamModel
import Goldbach.SieveRangeLevelsAuxArc
import Mathlib.MeasureTheory.Function.Floor

/-! The real representative of the local wide chart, with the numerator
normalized for the established continuous box estimates. -/

namespace GoldbachT12.B1

noncomputable def upstreamWideArc {X : ℕ} (chart : WideFareyChart X) (x : ℝ) : Goldbach.ArcData :=
  let α : Torus := x
  let q := chart.denominator α
  let b := (chart.numerator α % (q : ℤ)).natAbs
  let β := chart.offset α
  ⟨q, b, β, ⌊x - ((b : ℝ) / q + β)⌋⟩

theorem upstreamWideArc_spec {X : ℕ} (chart : WideFareyChart X) (x : ℝ) :
    let d := upstreamWideArc chart x
    1 ≤ d.q ∧ d.q ≤ Goldbach.Q X ∧ d.num < d.q ∧ d.num.Coprime d.q ∧
      |d.β| ≤ 2 / ((d.q : ℝ) * Real.sqrt (Goldbach.x X)) ∧
      x = (d.num : ℝ) / d.q + d.β + d.shift := by
  let α : Torus := x
  let q := chart.denominator α
  let a := chart.numerator α
  let β := chart.offset α
  let b := (a % (q : ℤ)).natAbs
  have hq : 0 < q := chart.denominator_pos α
  have hqz : 0 < (q : ℤ) := by exact_mod_cast hq
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hQ : Goldbach.Q X = Nat.sqrt X := Real.nat_floor_real_sqrt_eq_nat_sqrt
  have hb : (b : ℤ) = a % q := Int.natAbs_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have hbq : b < q := by
    have h : (b : ℤ) < q := by rw [hb]; exact Int.emod_lt_of_pos a hqz
    exact_mod_cast h
  have hcop : b.Coprime q := by
    have hg := Int.gcd_emod a (q : ℤ)
    rw [Int.gcd_def, Int.gcd_def, Int.natAbs_natCast] at hg
    exact hg.trans (chart.reduced α)
  have hqle : q ≤ Goldbach.Q X := by rw [hQ]; exact chart.denominator_le α
  refine ⟨hq, hqle, hbq, hcop, chart.offset_le α, ?_⟩
  have hdiv : (b : ℝ) + ((a / (q : ℤ) : ℤ) : ℝ) * q = a := by
    have h : (b : ℤ) + (a / (q : ℤ)) * (q : ℤ) = a := by
      rw [hb]
      exact Int.emod_add_ediv_mul a (q : ℤ)
    exact_mod_cast h
  have hbase : (a : ℝ) / q + β = (b : ℝ) / q + β + ((a / (q : ℤ) : ℤ) : ℝ) := by
    field_simp [hqr]
    linarith only [hdiv]
  have hz : (((a / (q : ℤ) : ℤ) : ℝ) : Torus) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨a / (q : ℤ), by simp⟩
  have hrep : (((b : ℝ) / q + β : ℝ) : Torus) = α := by
    have hrep := chart.represents α
    change (((a : ℝ) / q + β : ℝ) : Torus) = α at hrep
    rwa [hbase, AddCircle.coe_add, hz, add_zero] at hrep
  have hdiff : ((x - ((b : ℝ) / q + β) : ℝ) : Torus) = 0 := by
    rw [AddCircle.coe_sub, hrep, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hdiff
  simp only [zsmul_eq_mul, mul_one] at hk
  change x = (b : ℝ) / q + β + (⌊x - ((b : ℝ) / q + β)⌋ : ℤ)
  rw [← hk, Int.floor_intCast]
  linarith only [hk]

theorem upstreamWideArc_height {X : ℕ} (chart : WideFareyChart X) (x : ℝ) :
    Goldbach.B X (upstreamWideArc chart x) = chart.height (x : Torus) := rfl

noncomputable def upstreamWideIndex {X : ℕ} (chart : WideFareyChart X) (x : ℝ) : ℕ × ℕ × ℤ :=
  let d := upstreamWideArc chart x
  (d.q, d.num, d.shift)

theorem measurable_upstreamWideIndex {X : ℕ} (chart : WideFareyChart X) :
    Measurable (upstreamWideIndex chart) := by
  let q (x : ℝ) := chart.denominator (x : Torus)
  let a (x : ℝ) := chart.numerator (x : Torus)
  let b (x : ℝ) := (a x % (q x : ℤ)).natAbs
  let β (x : ℝ) := chart.offset (x : Torus)
  have hc : Measurable ((↑) : ℝ → Torus) := AddCircle.measurable_mk'
  have hq : Measurable q := chart.denominator_measurable.comp hc
  have ha : Measurable a := chart.numerator_measurable.comp hc
  have hβ : Measurable β := chart.offset_measurable.comp hc
  have hb : Measurable b :=
    (measurable_of_countable (fun p : ℤ × ℕ ↦ (p.1 % (p.2 : ℤ)).natAbs)).comp (ha.prodMk hq)
  have hq' : Measurable (fun x ↦ (q x : ℝ)) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hq
  have hb' : Measurable (fun x ↦ (b x : ℝ)) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hb
  exact hq.prodMk (hb.prodMk (Int.measurable_floor.comp (measurable_id.sub ((hb'.div hq').add hβ))))

#print axioms upstreamWideArc_spec
#print axioms upstreamWideArc_height
#print axioms measurable_upstreamWideIndex

end GoldbachT12.B1
