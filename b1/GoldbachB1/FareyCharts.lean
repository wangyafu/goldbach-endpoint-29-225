import GoldbachT12.Core
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Measurable charts obtained by choosing the first rational approximation
of a measurable real representative. -/

namespace GoldbachT12.B1

private def rationalAt (n : ℕ) : ℚ := (Encodable.decode n).getD 0

private noncomputable def circleRepresentative (α : Torus) : ℝ :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0 α).val

private theorem measurable_circleRepresentative : Measurable circleRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private theorem circleRepresentative_coe (α : Torus) : (circleRepresentative α : Torus) = α :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0).symm_apply_apply α

noncomputable def narrowFareyChart (X : ℕ) (hX : 1 ≤ X) : NarrowFareyChart X := by
  classical
  let Q := Nat.sqrt X
  have hQ : 0 < Q := by
    change 1 ≤ Nat.sqrt X
    exact Nat.le_sqrt.mpr (by simpa using hX)
  let admissible (α : Torus) (n : ℕ) : Prop :=
    (rationalAt n).den ≤ Q ∧
      |circleRepresentative α - (rationalAt n : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (rationalAt n).den)
  have hex (α : Torus) : ∃ n, admissible α n := by
    obtain ⟨q, hβ, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le (circleRepresentative α) hQ
    refine ⟨Encodable.encode q, ?_⟩
    simpa only [admissible, rationalAt, Encodable.encodek, Option.getD_some] using And.intro hq hβ
  let index (α : Torus) := Nat.find (hex α)
  have hindex : Measurable index := by
    refine measurable_find hex fun n ↦ ?_
    by_cases hn : (rationalAt n).den ≤ Q
    · have hmeas : Measurable (fun α ↦ |circleRepresentative α - (rationalAt n : ℝ)|) :=
        continuous_abs.measurable.comp (measurable_circleRepresentative.sub measurable_const)
      simpa only [admissible, hn, true_and] using measurableSet_le hmeas
        (measurable_const (a := 1 / (((Q : ℝ) + 1) * (rationalAt n).den)))
    · simp [admissible, hn]
  let r (α : Torus) := rationalAt (index α)
  have hr (α : Torus) : admissible α (index α) := Nat.find_spec (hex α)
  have hn : Measurable (fun α ↦ (r α).num) :=
    (measurable_of_countable (fun n ↦ (rationalAt n).num)).comp hindex
  have hd : Measurable (fun α ↦ (r α).den) :=
    (measurable_of_countable (fun n ↦ (rationalAt n).den)).comp hindex
  have hcast : Measurable (fun α ↦ ((r α : ℚ) : ℝ)) :=
    (measurable_of_countable (fun n ↦ (rationalAt n : ℝ))).comp hindex
  refine ⟨⟨fun α ↦ (r α).num, fun α ↦ (r α).den,
    fun α ↦ circleRepresentative α - (r α : ℝ), hn, hd, measurable_circleRepresentative.sub hcast,
    fun α ↦ (r α).den_pos, fun α ↦ (hr α).1, fun α ↦ (r α).reduced, ?_⟩, ?_⟩
  · intro α
    have he : ((r α).num : ℝ) / (r α).den + (circleRepresentative α - (r α : ℝ)) =
        circleRepresentative α := by rw [← Rat.cast_def]; ring
    rw [he, circleRepresentative_coe]
  · intro α
    simpa only [mul_comm] using (hr α).2

noncomputable def wideFareyChart (X : ℕ) (hX : 1 ≤ X) : WideFareyChart X := by
  let narrow := narrowFareyChart X hX
  refine ⟨narrow.toFareyChart, fun α ↦ (narrow.offset_le α).trans ?_⟩
  have hq : 0 < (narrow.denominator α : ℝ) := Nat.cast_pos.mpr (narrow.denominator_pos α)
  have hs : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hX)
  have hcap : Real.sqrt (X : ℝ) ≤ (Nat.sqrt X : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ.le
  calc
    _ ≤ 1 / ((narrow.denominator α : ℝ) * Real.sqrt X) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hq hs) (mul_le_mul_of_nonneg_left hcap hq.le)
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (mul_pos hq hs).le

#print axioms narrowFareyChart
#print axioms wideFareyChart

end GoldbachT12.B1
