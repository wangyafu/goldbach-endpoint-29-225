import GoldbachT12.Comparison.ArchivedSimplexMass
import GoldbachT12.Comparison.CellMassSum
import Mathlib.Tactic.FinCases

/-! One-dimensional cuts of the ordered degree-two region. -/

open MeasureTheory Set
open scoped BigOperators Matrix

namespace GoldbachT12.T12

def degreeTwoVertices (a b : ℚ) : Fin 2 → Fin 2 → ℚ :=
  ![![a, 1-a], ![b, 1-b]]

def degreeTwoInterval (a b : ℝ) : Set (Fin 1 → ℝ) :=
  {x | a ≤ x 0 ∧ x 0 ≤ b}

noncomputable def degreeTwoDensity (x : Fin 1 → ℝ) : ℝ :=
  ∏ i, (completeProjectedPoint x i)⁻¹

private theorem degreeTwoInterval_image (a b : ℝ) :
    degreeTwoInterval a b = (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) '' Icc a b := by
  ext x
  constructor
  · intro hx
    refine ⟨x 0, hx, ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
  · rintro ⟨t, ht, rfl⟩
    exact ht

private theorem degreeTwoInterval_compact (a b : ℝ) : IsCompact (degreeTwoInterval a b) := by
  rw [degreeTwoInterval_image]
  exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)

theorem degreeTwoInterval_integrable {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IntegrableOn degreeTwoDensity (degreeTwoInterval a b) := by
  apply ContinuousOn.integrableOn_compact (degreeTwoInterval_compact a b)
  have h : degreeTwoDensity = fun x : Fin 1 → ℝ ↦ (x 0)⁻¹ * (1-x 0)⁻¹ := by
    funext x
    simp [degreeTwoDensity, completeProjectedPoint, mul_comm]
  rw [h]
  refine ((continuous_apply 0).continuousOn.inv₀ fun x hx ↦ ?_).mul
    ((continuous_const.sub (continuous_apply 0)).continuousOn.inv₀ fun x hx ↦ ?_)
  · exact (ha.trans_le hx.1).ne'
  · exact sub_ne_zero.mpr (hx.2.trans_lt hb).ne'

private theorem degreeTwoProjection {a b : ℚ} (h : a < b)
    (hd : (simplexEdgeMatrix (fun j i ↦ ((degreeTwoVertices a b j i : ℚ) : ℝ))).det ≠ 0) :
    projectedSimplexMap (fun j i ↦ ((degreeTwoVertices a b j i : ℚ) : ℝ)) hd '' coordinateSimplex 1 1 =
      degreeTwoInterval a b := by
  have hh : (a : ℝ) < b := by exact_mod_cast h
  have he (x : Fin 1 → ℝ) :
      projectedSimplexMap (fun j i ↦ ((degreeTwoVertices a b j i : ℚ) : ℝ)) hd x 0 =
        (a : ℝ) + ((b : ℝ)-a)*x 0 := by
    rw [projectedSimplexMap_apply]
    simp [affineSimplexCoordinate, barycentric, degreeTwoVertices, Fin.sum_univ_two]
    ring
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hu : x 0 ≤ 1 := by simpa only [Fin.sum_univ_one] using hx.2
    have hden : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr hh.le
    change (a : ℝ) ≤ _ ∧ _ ≤ (b : ℝ)
    rw [he]
    exact ⟨by linarith only [mul_nonneg hden (hx.1 0)],
      by linarith only [mul_le_mul_of_nonneg_left hu hden]⟩
  · intro hy
    let x : Fin 1 → ℝ := fun _ ↦ (y 0-a)/(b-a)
    have hy' : (a : ℝ) ≤ y 0 ∧ y 0 ≤ b := hy
    have hden : 0 < (b : ℝ)-a := sub_pos.mpr hh
    refine ⟨x, ⟨fun _ ↦ div_nonneg (sub_nonneg.mpr hy'.1) hden.le, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_one]
      exact (div_le_one hden).mpr (sub_le_sub_right hy'.2 _)
    · funext i
      rw [Subsingleton.elim i 0, he]
      change (a : ℝ) + ((b:ℝ)-a)*((y 0-a)/(b-a)) = y 0
      field_simp [hden.ne']
      ring

def degreeTwoReplay (a b : ℚ) : Option (ℤ × ℤ) :=
  if 0 < a ∧ a < b ∧ b < 1 then
    let v := degreeTwoVertices a b
    (archiveSimplexOrder v).map (archiveSimplexBoundsAt v)
  else none

theorem degreeTwoReplay_sound {a b : ℚ} {bounds : ℤ × ℤ}
    (h : degreeTwoReplay a b = some bounds) :
    (0 < a ∧ a < b ∧ b < 1) ∧
    (bounds.1 : ℝ)/(10^26) ≤ (∫ x in degreeTwoInterval a b, degreeTwoDensity x) ∧
    (∫ x in degreeTwoInterval a b, degreeTwoDensity x) ≤ (bounds.2 : ℝ)/(10^26) := by
  unfold degreeTwoReplay at h
  split at h
  · rename_i hh
    obtain ⟨s, hs, hb⟩ := Option.map_eq_some_iff.mp h
    have hpos (j i : Fin 2) : 0 < degreeTwoVertices a b j i := by
      fin_cases j <;> fin_cases i <;> simp [degreeTwoVertices] <;> linarith only [hh.1, hh.2.1, hh.2.2]
    have hdet : (simplexEdgeMatrix (degreeTwoVertices a b)).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      simpa [simplexEdgeMatrix, degreeTwoVertices] using (sub_pos.mpr hh.2.1).ne'
    have hsum (j : Fin 2) : ∑ i, degreeTwoVertices a b j i = 1 := by
      fin_cases j <;> simp [degreeTwoVertices, Fin.sum_univ_two]
    have hs' := archiveSimplexBoundsAt_sound (by decide : 1 ≤ 1) (by decide) (degreeTwoVertices a b)
      hpos hdet hsum hs
    dsimp only at hs'
    rw [degreeTwoProjection hh.2.1 _, hb] at hs'
    exact ⟨hh, hs'⟩
  · contradiction

#print axioms degreeTwoInterval_integrable
#print axioms degreeTwoReplay_sound

end GoldbachT12.T12
