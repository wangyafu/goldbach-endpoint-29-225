import GoldbachB1.SampledFareyChart
import GoldbachT12.Endpoint.FareyTransfer

/-! The continuous low arcs may use the same narrow chart as the prefix transfer. -/

open Filter

namespace GoldbachT12.B1

open Endpoint L15

noncomputable section

theorem farey_lowNarrow_height_eq {X : ℕ} (hX : 0 < X)
    (narrow : NarrowFareyChart X) (wide : WideFareyChart X) (α : Torus) {M : ℝ}
    (hM : narrow.height α ≤ M) (hsmall : 3 * M < Real.sqrt X) :
    narrow.height α = wide.height α := by
  let q := (wide.denominator α : ℝ)
  let d := (narrow.denominator α : ℝ)
  let β := wide.offset α
  let γ := narrow.offset α
  let s := Real.sqrt (X : ℝ)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hq : 0 < q := Nat.cast_pos.mpr (wide.denominator_pos α)
  have hd : 0 < d := Nat.cast_pos.mpr (narrow.denominator_pos α)
  have hqs : q ≤ s := by
    exact (Nat.cast_le.mpr (wide.denominator_le α)).trans (Real.nat_sqrt_le_real_sqrt (a := X))
  have hdM : d ≤ M := (farey_height_ge_denominator narrow.toFareyChart α).trans hM
  have hu : d * (1 + (X : ℝ) * |γ|) ≤ M := hM
  have hv : |β| * (q * s) ≤ 2 := (le_div_iff₀ (mul_pos hq hs)).mp (wide.offset_le α)
  have hβ : q * d * |β| * s ≤ 2 * M := by
    calc
      _ = (|β| * (q * s)) * d := by ring
      _ ≤ 2 * d := mul_le_mul_of_nonneg_right hv hd.le
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left hdM (by norm_num)
  have hγ : q * d * |γ| * s ≤ M := by
    have hqx : q * s ≤ X := (mul_le_mul_of_nonneg_right hqs hs.le).trans_eq (Real.mul_self_sqrt hx.le)
    calc
      _ = (q * s) * (d * |γ|) := by ring
      _ ≤ (X : ℝ) * (d * |γ|) := mul_le_mul_of_nonneg_right hqx (by positivity)
      _ ≤ M := by nlinarith only [hu, hd.le]
  have hclose : q * d * (|γ| + |β|) < 1 := by
    apply lt_of_mul_lt_mul_right _ hs.le
    nlinarith only [hsmall, hβ, hγ]
  obtain ⟨hqd, hoff⟩ := reduced_farey_eq_of_close (wide.denominator_pos α) (narrow.denominator_pos α)
    (wide.reduced α) (narrow.reduced α) ((wide.represents α).trans (narrow.represents α).symm) hclose
  unfold FareyChart.height
  rw [hqd, hoff]

theorem eventually_farey_heightMargin {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, 3 ≤ X ∧ 3 * (X : ℝ) ^ ρ < Real.sqrt X ∧ 2 * (X : ℝ) ^ ρ < (Nat.sqrt X : ℝ) := by
  have h := (tendsto_rpow_atTop (show 0 < 1 / 2 - ρ by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop 4, eventually_ge_atTop (3 : ℕ)] with X hX h3
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hpow : 1 ≤ (X : ℝ) ^ ρ := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hρ₀
  change (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 - ρ) at hX
  have hp := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hx.le ρ)
  rw [← Real.rpow_add hx, show (1 / 2 - ρ : ℝ) + ρ = 1 / 2 by ring, ← Real.sqrt_eq_rpow] at hp
  have hf := Real.real_sqrt_lt_nat_sqrt_succ (a := X)
  exact ⟨h3, by linarith only [hp, hpow], by linarith only [hp, hpow, hf]⟩

theorem eventually_farey_lowSet_eq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart X),
      {α | narrow.height α < (X : ℝ) ^ ρ} = {α | wide.height α < (X : ℝ) ^ ρ} := by
  filter_upwards [eventually_farey_heightMargin hρ₀ hρ₁] with X hX
  intro narrow wide
  ext α
  change narrow.height α < (X : ℝ) ^ ρ ↔ wide.height α < (X : ℝ) ^ ρ
  constructor
  · intro h
    rw [← farey_lowNarrow_height_eq (by omega : 0 < X) narrow wide α h.le hX.2.1]
    exact h
  · intro h
    rw [farey_lowWide_height_eq narrow wide α h.le hX.2.2]
    exact h

#print axioms farey_lowNarrow_height_eq
#print axioms eventually_farey_lowSet_eq

end

end GoldbachT12.B1
