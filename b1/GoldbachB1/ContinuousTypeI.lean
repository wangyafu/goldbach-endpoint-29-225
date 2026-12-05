import GoldbachB1.NarrowArcBridge
import Goldbach.SieveRangePiecesAuxLevel
import Batteries.Tactic.OpenPrivate

/-! Use the upstream second-arc block bound for an ordinary Type I sum at
every real frequency of the narrow chart. -/

open Filter Finset Goldbach
open SieveRangePieces (one_lt_x one_le_L mem_sides_bounds sum_dyadic)
open scoped Classical
open private sides_card_log interval_norm block_bound from Goldbach.SieveRangePiecesAuxLevel

namespace GoldbachT12.B1

noncomputable section

def typeIWindowSum {ι : Type*} (pieces : ℕ → ℕ → Finset ι)
    (lo hi : ℕ → ℕ → ι → ℕ) (weight : ℕ → ℕ → ι → ℂ) (X : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 (Y X), ∑ i ∈ pieces X k, weight X k i *
    ∑ j ∈ Ioc (lo X k i) (min (hi X k i) (X / k)), e ((k : ℝ) * j * α)

theorem ordinary_typeI_continuous {ι τ : Type*} {u : ℝ} (hu : u ≤ 1)
    (pieces : ℕ → ℕ → Finset ι) (lo hi : τ → ℕ → ℕ → ι → ℕ) (weight : τ → ℕ → ℕ → ι → ℂ)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ q : τ, ∀ n ∈ Icc 1 (Y X), (∑ i ∈ pieces X n, ‖weight q X n i‖) ≤ x X ^ ε ∧
        (x X ^ u < (n : ℝ) → pieces X n = ∅)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ (q : τ) (chart : NarrowFareyChart X) (α : ℝ),
      8 ≤ chart.height (α : Torus) →
        ‖typeIWindowSum pieces (lo q) (hi q) (weight q) X α‖ ≤
          x X ^ ε * (x X ^ u + x X / chart.height (α : Torus)) := by
  intro ε hε
  obtain ⟨C, hC, hblock⟩ := ps_multiplier_blocks_of
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of (64 * C) (ε / 2) 2 (half_pos hε)
  filter_upwards [hbudget (ε / 2) (half_pos hε), eventually_ge_atTop (16 : ℕ), eventually_ge_atTop Xl]
    with X hw hX hXl
  intro q chart α hh
  have hX3 : 3 ≤ X := by omega
  have hX₀ : 0 < X := by omega
  have hx := one_lt_x hX3
  have hx₀ := zero_lt_one.trans hx
  let H := x X ^ u
  let E := x X ^ (ε / 2)
  let β := chart.height (α : Torus)
  have hHX : H ≤ x X := (Real.rpow_le_rpow_of_exponent_le hx.le hu).trans_eq (Real.rpow_one _)
  have hβ : 1 ≤ β := (by norm_num : (1 : ℝ) ≤ 8).trans hh
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hn : 0 ≤ H + x X / β := by dsimp only [H]; positivity
  have harc := upstreamNarrowArc_spec hX₀ chart α
  obtain ⟨d, hd, hdl, hdu, hdb⟩ := (sr_second_arc_of X α _ hX harc).2.2
  have hq : 2 ≤ d.q := by
    have h : (2 : ℝ) ≤ d.q := by change β / 4 ≤ (d.q : ℝ) at hdl; linarith only [hdl, hh]
    exact_mod_cast h
  let F (n : ℕ) : ℂ := if n ∈ Icc 1 (Y X) then
    ∑ i ∈ pieces X n, weight q X n i * ∑ j ∈ Ioc (lo q X n i) (min (hi q X n i) (X / n)),
      e ((n : ℝ) * j * α) else 0
  have hF (n : ℕ) (hn : n ∉ Icc 1 (Y X)) : F n = 0 := if_neg hn
  have hdyadic (D : ℕ) (hD : D ∈ srSides X) : ‖∑ n ∈ J_N D, F n‖ ≤
      (32 * C * L X) * E * (H + x X / β) := by
    have hD₀ := (mem_sides_bounds hD).1
    have hCE : 0 ≤ (32 * C * L X) * E := by positivity [one_le_L hX3]
    by_cases hDH : (D : ℝ) ≤ H
    · have hDX : D ≤ X := Nat.cast_le.mp (hDH.trans hHX)
      have hb (n : ℕ) (hn : n ∈ J_N D) : ‖F n‖ ≤ E * geomMajorant (X / D) ((n : ℝ) * α) := by
        by_cases hnm : n ∈ Icc 1 (Y X)
        · simp only [F, if_pos hnm]
          have hDn := (mem_Ico.mp hn).1
          have hcap : X / n ≤ X / D := (Nat.le_div_iff_mul_le hD₀).mpr
            ((Nat.mul_le_mul_left _ hDn).trans (Nat.div_mul_le_self X n))
          calc
            _ ≤ ∑ i ∈ pieces X n, ‖weight q X n i‖ * geomMajorant (X / D) ((n : ℝ) * α) := by
              apply norm_sum_le_of_le
              intro i _
              rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              simpa only [mul_comm (n : ℝ), mul_assoc] using
                interval_norm (lo q X n i) (min (hi q X n i) (X / n)) (X / D) ((n : ℝ) * α)
                  ((Nat.sub_le _ _).trans ((min_le_right _ _).trans hcap))
            _ = (∑ i ∈ pieces X n, ‖weight q X n i‖) * geomMajorant (X / D) ((n : ℝ) * α) := by rw [sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hw q n hnm).1 (TypeI.geomMajorant_nonneg _ _)
        · rw [hF n hnm, norm_zero]
          exact mul_nonneg (by positivity) (TypeI.geomMajorant_nonneg _ _)
      calc
        _ ≤ ∑ n ∈ J_N D, E * geomMajorant (X / D) ((n : ℝ) * α) := norm_sum_le_of_le _ hb
        _ ≤ E * (32 * C * L X * ((D : ℝ) + x X / β)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (block_bound hX3 hD₀ hDX hβ hd hq hdl hdu hdb hC hblock) (by positivity)
        _ = (32 * C * L X) * E * ((D : ℝ) + x X / β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hDH _) hCE
    · have hz : (∑ n ∈ J_N D, F n) = 0 := by
        apply sum_eq_zero
        intro n hn
        by_cases hnm : n ∈ Icc 1 (Y X)
        · have hs := (lt_of_not_ge hDH).trans_le (Nat.cast_le.mpr (mem_Ico.mp hn).1)
          simp [F, (hw q n hnm).2 hs]
        · exact hF n hnm
      rw [hz, norm_zero]
      exact mul_nonneg hCE hn
  have heq : typeIWindowSum pieces (lo q) (hi q) (weight q) X α = ∑ n ∈ Icc 1 (Y X), F n :=
    sum_congr rfl fun _ hn ↦ (if_pos hn).symm
  have hcost : 64 * C * L X ^ 2 ≤ E := by
    simpa [abs_of_pos (by positivity : 0 < 64 * C)] using hl X hXl
  change ‖typeIWindowSum pieces (lo q) (hi q) (weight q) X α‖ ≤ _
  rw [heq, sum_dyadic X F hF]
  calc
    _ ≤ ∑ D ∈ srSides X, (32 * C * L X) * E * (H + x X / β) := norm_sum_le_of_le _ hdyadic
    _ ≤ (64 * C * L X ^ 2) * E * (H + x X / β) := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (sides_card_log hX3)
        (by positivity [one_le_L hX3] : 0 ≤ (32 * C * L X) * E * (H + x X / β))).trans_eq (by ring)
    _ ≤ E * E * (H + x X / β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity)) hn
    _ = _ := by dsimp only [E, H, β]; rw [← Real.rpow_add hx₀, add_halves]

#print axioms ordinary_typeI_continuous

end

end GoldbachT12.B1
