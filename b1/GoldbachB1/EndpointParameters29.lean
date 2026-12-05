import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Fit the two analytic estimates and the prefix cost strictly inside the clipped DS6 walls. -/

namespace GoldbachT12.B1

theorem exists_endpoint29_parameters {uI uShort cap : ℝ}
    (hI : uI < (1 + 29 / 225) / 2) (hShort : uShort < 1 / 8 + (29 / 225) / 4) (hcap : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧
      let t : ℝ := 29 / 225
      let a := t - ε
      let t' := t - ε / 2
      let r := ε / 4000
      let s := r / 16
      let θ := r / 100
      let ξ := θ
      let vs := 1 / 8 + a / 4 - ε
      let u := (uI + (1 + t) / 2) / 2
      0 < r ∧ r < 1 / 400 ∧ 2000 * r ≤ a ∧ a < 1 / 6 ∧ 2000 * r ≤ ε ∧
      2 * r ≤ 1 / 240 ∧ 0 < s ∧ 2 * s < r / 4 ∧ a + 2 * s < t' ∧ t' + 2 * θ < t ∧
      0 < θ ∧ θ ≤ 1 / 2 ∧ θ + 1 / 240 < 1 / 120 ∧
      uI + θ / 2 ≤ u ∧ 2 * u < 1 + t ∧ u ≤ 1 ∧
      0 ≤ vs ∧ uShort < (1 - θ) * vs ∧ 0 < ξ ∧ ξ < cap ∧
      2 * (θ + ξ) < ((3 * r / 4 - s) / 2) * (1 - θ) := by
  let ε := min (1 / 1000 : ℝ) (min (cap / 2)
    (min (((1 + 29 / 225) / 2 - uI) / 4) ((1 / 8 + (29 / 225) / 4 - uShort) / 4)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hcap)
    (lt_min (by linarith) (by linarith)))
  have hε₁ : ε ≤ 1 / 1000 := min_le_left _ _
  have hεc : ε ≤ cap / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrest := (min_le_right (1 / 1000 : ℝ) (min (cap / 2)
    (min (((1 + 29 / 225) / 2 - uI) / 4) ((1 / 8 + (29 / 225) / 4 - uShort) / 4))))
  have hεI : ε ≤ ((1 + 29 / 225) / 2 - uI) / 4 :=
    hrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεS : ε ≤ (1 / 8 + (29 / 225) / 4 - uShort) / 4 :=
    hrest.trans ((min_le_right _ _).trans (min_le_right _ _))
  let r := ε / 4000
  let s := r / 16
  let θ := r / 100
  let v := 1 / 8 + (29 / 225 - ε) / 4 - ε
  have hθ₀ : 0 ≤ θ := by dsimp only [θ, r]; positivity
  have hv : v ≤ 1 := by dsimp only [v]; linarith only [hε]
  have hcost : θ * v ≤ θ := mul_le_of_le_one_right hθ₀ hv
  have hvshort : uShort < (1 - θ) * v := by
    rw [sub_mul, one_mul]
    dsimp only [v, θ, r] at hcost ⊢
    linarith only [hε, hεS, hcost]
  have hθ₁ : (1 / 2 : ℝ) ≤ 1 - θ := by dsimp only [θ, r]; linarith only [hε₁]
  have hδ₀ : 0 ≤ (3 * r / 4 - s) / 2 := by dsimp only [r, s]; linarith only [hε]
  have hsave := mul_le_mul_of_nonneg_left hθ₁ hδ₀
  refine ⟨ε, hε, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvshort, ?_, ?_, ?_⟩
  all_goals first | linarith only [hε, hε₁, hεc, hcap, hI, hεI] | (dsimp only [s, θ, r] at hsave; linarith only [hε, hsave])

#print axioms exists_endpoint29_parameters

end GoldbachT12.B1
