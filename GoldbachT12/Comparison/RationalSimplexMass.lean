import GoldbachT12.Comparison.ProjectedSimplex
import Mathlib.Data.Rat.Floor

/-! Rational replay of the certified projected simplex interval. -/

open MeasureTheory Set
open scoped BigOperators Matrix
open Finset.Nat

namespace GoldbachT12.T12

private theorem cast_barycentric {n : ℕ} (x : Fin n → ℚ) (j : Fin (n+1)) :
    (barycentric (𝕜 := ℚ) x j : ℝ) = barycentric (fun i ↦ (x i : ℝ)) j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [barycentric]

private theorem cast_density {n k : ℕ} (v : Fin (n+1) → Fin k → ℚ) (x : Fin n → ℚ) :
    (simplexReciprocalDensity (K := ℚ) v x : ℝ) =
      simplexReciprocalDensity (fun j i ↦ (v j i : ℝ)) (fun i ↦ (x i : ℝ)) := by
  simp only [simplexReciprocalDensity, affineSimplexCoordinate, Rat.cast_prod, Rat.cast_inv,
    Rat.cast_sum, Rat.cast_mul, cast_barycentric]

theorem cast_simplexFloorEstimate {n k : ℕ} (v : Fin (n+1) → Fin k → ℚ)
    (nodes : List (RationalSimplexNode n)) (scale : ℚ) :
    (simplexFloorEstimate (K := ℚ) v nodes scale : ℝ) =
      simplexFloorEstimate (fun j i ↦ (v j i : ℝ)) nodes (scale : ℝ) := by
  simp only [simplexFloorEstimate, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Rat.floor_cast (α := ℝ) (scale * simplexReciprocalDensity v _),
    Rat.cast_mul, cast_density]
  norm_cast

theorem cast_simplexErrorBudget {n k : ℕ} (nodes : List (RationalSimplexNode n))
    (c ρ : Fin k → ℚ) (N : ℕ) (R scale : ℚ) :
    (simplexErrorBudget (K := ℚ) nodes c ρ N R scale : ℝ) =
      simplexErrorBudget nodes (fun j ↦ (c j : ℝ)) (fun j ↦ (ρ j : ℝ)) N (R : ℝ) (scale : ℝ) := by
  simp [simplexErrorBudget, completeHomogeneous, powerMonomial, Rat.cast_sum, Rat.cast_prod]

theorem cast_simplexEdgeDet {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) :
    ((simplexEdgeMatrix v).det : ℝ) = (simplexEdgeMatrix (fun j i ↦ (v j i : ℝ))).det := by
  rw [show ((simplexEdgeMatrix v).det : ℝ) = (Rat.castHom ℝ) (simplexEdgeMatrix v).det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [simplexEdgeMatrix, RingHom.mapMatrix_apply]

def rationalProjectedVolume {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) : ℚ :=
  |(simplexEdgeMatrix v).det| / (n.factorial : ℚ)

def rationalSimplexInterval {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (nodes : List (RationalSimplexNode n)) (c ρ : Fin (n+1) → ℚ) (N : ℕ) (R scale : ℚ) : ℤ × ℤ :=
  let approx := simplexFloorEstimate v nodes scale
  let error := simplexErrorBudget nodes c ρ N R scale
  let vol := rationalProjectedVolume v
  (max 0 ⌊(approx-error)*vol*scale⌋, ⌈(approx+error)*vol*scale⌉)

theorem rationalSimplexInterval_sound {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (hv : (simplexEdgeMatrix v).det ≠ 0) (hsum : ∀ j, ∑ i, v j i = 1)
    (c ρ : Fin (n+1) → ℚ) (N : ℕ) {R scale : ℚ} (hc : ∀ i, 0 < c i)
    (hR : 0 ≤ R) (hR₁ : R < 1) (hvertex : ∀ j i, |1-v j i/c i| ≤ ρ i) (hle : ∀ i, ρ i ≤ R)
    (hq₁ : (((N+(n+1):ℕ):ℚ)/((N+1:ℕ):ℚ))*R < 1) (hs : 0 < scale)
    {nodes : List (RationalSimplexNode n)} (hnodes : checkSimplexNodes nodes = true)
    (hmom : checkSimplexMoments nodes (N-1) = true) :
    let vReal : Fin (n+1) → Fin (n+1) → ℝ := fun j i ↦ v j i
    let hvReal : (simplexEdgeMatrix vReal).det ≠ 0 :=
      fun he ↦ hv (Rat.cast_eq_zero.mp ((cast_simplexEdgeDet v).trans he))
    let mass := ∫ y in projectedSimplexMap vReal hvReal '' coordinateSimplex n 1,
      ∏ i, (completeProjectedPoint y i)⁻¹
    let bounds := rationalSimplexInterval v nodes c ρ N R scale
    (bounds.1 : ℝ)/(scale : ℝ) ≤ mass ∧ mass ≤ (bounds.2 : ℝ)/(scale : ℝ) := by
  dsimp only
  have h := projectedSimplex_mass_enclosure (fun j i ↦ (v j i : ℝ))
    (fun he ↦ hv (Rat.cast_eq_zero.mp ((cast_simplexEdgeDet v).trans he)))
    (fun j ↦ by exact_mod_cast hsum j) (fun i ↦ (c i : ℝ)) (fun i ↦ (ρ i : ℝ))
    (R := (R : ℝ)) (scale := (scale : ℝ)) N
    (fun i ↦ by exact_mod_cast hc i) (by exact_mod_cast hR) (by exact_mod_cast hR₁)
    (fun j i ↦ by exact_mod_cast hvertex j i) (fun i ↦ by exact_mod_cast hle i)
    (by simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).2 hq₁)
    (by exact_mod_cast hs) hnodes hmom
  dsimp only at h
  have hvol : (rationalProjectedVolume v : ℝ) =
      |(simplexEdgeMatrix (fun j i ↦ (v j i : ℝ))).det|/(n.factorial : ℝ) := by
    simp [rationalProjectedVolume, cast_simplexEdgeDet]
  rw [← cast_simplexFloorEstimate v, ← cast_simplexErrorBudget nodes c ρ, ← hvol] at h
  simpa only [rationalSimplexInterval, ← Rat.cast_add, ← Rat.cast_sub, ← Rat.cast_mul,
    Rat.floor_cast, Rat.ceil_cast] using h

#print axioms cast_simplexFloorEstimate
#print axioms cast_simplexErrorBudget
#print axioms cast_simplexEdgeDet
#print axioms rationalSimplexInterval_sound

end GoldbachT12.T12
