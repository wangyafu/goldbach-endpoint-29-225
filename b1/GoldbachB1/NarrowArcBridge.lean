import GoldbachB1.WideArcBridge

/-! Realize the local narrow chart as an upstream Dirichlet arc at every frequency. -/

namespace GoldbachT12.B1

noncomputable section

def narrowToWide {X : ℕ} (hX : 0 < X) (chart : NarrowFareyChart X) : WideFareyChart X where
  toFareyChart := chart.toFareyChart
  offset_le α := by
    have hq : (0 : ℝ) < chart.denominator α := Nat.cast_pos.mpr (chart.denominator_pos α)
    have hroot : (0 : ℝ) < Real.sqrt X := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hX)
    have hle := (Real.real_sqrt_lt_nat_sqrt_succ (a := X)).le
    exact (chart.offset_le α).trans ((one_div_le_one_div_of_le (mul_pos hq hroot)
      (mul_le_mul_of_nonneg_left hle hq.le)).trans
      (div_le_div_of_nonneg_right (by norm_num) (mul_pos hq hroot).le))

theorem upstreamNarrowArc_spec {X : ℕ} (hX : 0 < X) (chart : NarrowFareyChart X) (α : ℝ) :
    Goldbach.Arc (Goldbach.Q X) α (upstreamWideArc (narrowToWide hX chart) α) := by
  let d := upstreamWideArc (narrowToWide hX chart) α
  obtain ⟨hq, hqQ, _, hcop, _, hrep⟩ := upstreamWideArc_spec (narrowToWide hX chart) α
  refine ⟨hq, hqQ, hcop, ?_, hrep⟩
  have hQ : Goldbach.Q X = Nat.sqrt X := Real.nat_floor_real_sqrt_eq_nat_sqrt
  rw [hQ, mul_comm]
  exact chart.offset_le (α : Torus)

#print axioms upstreamNarrowArc_spec

end

end GoldbachT12.B1
