import GoldbachB1.DrollModel
import GoldbachB1.FareyCharts
import Goldbach.SieveRangeDefs

/-! Realize the actual upstream rational center in the all-height Droll estimate. -/

namespace GoldbachT12.B1

noncomputable section

private def gridNarrowFareyChart (X k : ℕ) (hX : 3 ≤ X) : NarrowFareyChart X := by
  classical
  let α₀ : Torus := Goldbach.α_k X k
  let a := (Goldbach.chosenArc X k).val
  let base := narrowFareyChart X (by omega)
  let num (α : Torus) := if α = α₀ then (a.num : ℤ) else base.numerator α
  let den (α : Torus) := if α = α₀ then a.q else base.denominator α
  let off (α : Torus) := if α = α₀ then a.β else base.offset α
  have hs : MeasurableSet ({α₀} : Set Torus) := measurableSet_singleton α₀
  have ha := (Goldbach.chosenArc X k).property hX
  have hQ : Goldbach.Q X = Nat.sqrt X := Real.nat_floor_real_sqrt_eq_nat_sqrt
  have hn : 0 < a.q := ha.1
  have hd : a.q ≤ Nat.sqrt X := hQ ▸ ha.2.1
  have hc : Nat.Coprime ((a.num : ℤ).natAbs) a.q := by
    simpa only [Int.natAbs_natCast] using ha.2.2.1
  have ho : |a.β| ≤ 1 / ((a.q : ℝ) * ((Nat.sqrt X : ℝ) + 1)) := by
    simpa only [hQ, mul_comm] using ha.2.2.2.1
  have hrep : ((((a.num : ℤ) : ℝ) / (a.q : ℝ) + a.β : ℝ) : Torus) = α₀ := by
    have hshift : (((a.shift : ℤ) : ℝ) : Torus) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨a.shift, by simp⟩
    have h := congrArg (fun x : ℝ ↦ (x : Torus)) ha.2.2.2.2
    rw [AddCircle.coe_add, hshift, add_zero] at h
    simpa only [α₀, Int.cast_natCast] using h.symm
  refine ⟨⟨num, den, off, Measurable.ite hs measurable_const base.numerator_measurable,
    Measurable.ite hs measurable_const base.denominator_measurable,
    Measurable.ite hs measurable_const base.offset_measurable, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α
    by_cases h : α = α₀ <;> simp only [den, h, if_true, if_false]
    · exact hn
    · exact base.denominator_pos α
  · intro α
    by_cases h : α = α₀ <;> simp only [den, h, if_true, if_false]
    · exact hd
    · exact base.denominator_le α
  · intro α
    by_cases h : α = α₀ <;> simp only [num, den, h, if_true, if_false]
    · exact hc
    · exact base.reduced α
  · intro α
    by_cases h : α = α₀ <;> simp only [num, den, off, h, if_true, if_false]
    · exact hrep
    · exact base.represents α
  · intro α
    by_cases h : α = α₀ <;> simp only [den, off, h, if_true, if_false]
    · exact ho
    · exact base.offset_le α

private theorem gridNarrowFareyChart_height (X k : ℕ) (hX : 3 ≤ X) :
    (gridNarrowFareyChart X k hX).height (Goldbach.α_k X k : Torus) = Goldbach.B_k X k := by
  simp only [gridNarrowFareyChart, FareyChart.height, Goldbach.B_k, Goldbach.B, Goldbach.x, if_true]

/-- The profile difference bound at the upstream sample holds at every grid
height. The factor used on the continuous high arcs has no lower grid cutoff. -/
theorem droll_step_grid_envelope (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X R d k : ℕ) (ρ : ℕ → ℝ), 3 ≤ X → 1 ≤ R → 2 * R ≤ Nat.sqrt X → 1 ≤ d → d ≤ X →
        ‖modelFourier (2 * X) (fun n ↦ ρ n * (unitModel d n - ramanujanModel R n))
          (Goldbach.α_k X k : Torus)‖ ≤
          K * profileBV (2 * X) ρ * (X : ℝ) ^ ε * X / Goldbach.B_k X k := by
  obtain ⟨K, hK, hbound⟩ := droll_step_center_envelope ε hε
  refine ⟨K, hK, fun X R d k ρ hX hR hRarc hd hdX ↦ ?_⟩
  simpa only [gridNarrowFareyChart_height] using
    hbound X R d (gridNarrowFareyChart X k hX) ρ (Goldbach.α_k X k : Torus) hX hR hRarc hd hdX

#print axioms droll_step_grid_envelope

end

end GoldbachT12.B1
