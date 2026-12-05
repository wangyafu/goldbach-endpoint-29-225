import GoldbachT12.Comparison.SimplexAffineVolume
import GoldbachT12.Comparison.SimplexMassEnclosure

/-! Projecting the sum-one slice onto its first coordinates and computing its simplex mass. -/

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace GoldbachT12.T12

def simplexEdgeMatrix {K : Type*} [Sub K] {n : ℕ}
    (vertices : Fin (n+1) → Fin (n+1) → K) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ vertices j.succ i.castSucc - vertices 0 i.castSucc

noncomputable section

private def simplexEdgeEquiv {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofIsUnitDet (f := (simplexEdgeMatrix vertices).toLin')
    (v := Pi.basisFun ℝ (Fin n)) (v' := Pi.basisFun ℝ (Fin n)) (by
      change IsUnit (LinearMap.toMatrix' (simplexEdgeMatrix vertices).toLin').det
      rw [LinearMap.toMatrix'_toLin']
      exact isUnit_iff_ne_zero.mpr h)

def projectedSimplexMap {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  simplexAffineMap (simplexEdgeEquiv vertices h) (fun i ↦ vertices 0 i.castSucc)

def completeProjectedPoint {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc x (1-∑ i, x i)

theorem projectedSimplexMap_apply {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) (x : Fin n → ℝ) (i : Fin n) :
    projectedSimplexMap vertices h x i = affineSimplexCoordinate vertices i.castSucc x := by
  change vertices 0 i.castSucc + ((simplexEdgeMatrix vertices).toLin' x) i = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec,dotProduct,simplexEdgeMatrix,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,affineSimplexCoordinate,barycentric,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have he : (∑ j : Fin n, vertices j.succ i.castSucc*x j) = ∑ j : Fin n, x j*vertices j.succ i.castSucc :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [he]
  ring

theorem complete_projectedSimplexMap {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) (hsum : ∀ j, ∑ i, vertices j i = 1)
    (x : Fin n → ℝ) (i : Fin (n+1)) :
    completeProjectedPoint (projectedSimplexMap vertices h x) i = affineSimplexCoordinate vertices i x := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hs : ∑ j, affineSimplexCoordinate vertices j x = 1 := by
      unfold affineSimplexCoordinate
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hsum,mul_one,barycentric_sum]
    rw [Fin.sum_univ_castSucc] at hs
    simp only [completeProjectedPoint,Fin.snoc_last,projectedSimplexMap_apply]
    linarith only [hs]
  · simp only [completeProjectedPoint,Fin.snoc_castSucc,projectedSimplexMap_apply]

theorem projectedSimplex_mass_eq {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) (hsum : ∀ j, ∑ i, vertices j i = 1) :
    (∫ y in projectedSimplexMap vertices h '' coordinateSimplex n 1, ∏ i, (completeProjectedPoint y i)⁻¹) =
      (|(simplexEdgeMatrix vertices).det| / (n.factorial:ℝ)) *
        (∫ x, simplexReciprocalDensity vertices x ∂normalizedSimplexMeasure n) := by
  unfold projectedSimplexMap
  rw [integral_simplexAffineImage]
  have hdet : LinearMap.det (simplexEdgeEquiv vertices h).toLinearMap = (simplexEdgeMatrix vertices).det :=
    LinearMap.det_toLin' _
  rw [hdet]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ Finset.prod_congr rfl fun i _ ↦
    congrArg Inv.inv (complete_projectedSimplexMap vertices h hsum x i))

theorem projectedSimplex_isCompact {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) :
    IsCompact (projectedSimplexMap vertices h '' coordinateSimplex n 1) :=
  (coordinateSimplex_isCompact n 1).image (simplexAffineMap_continuous _ _)

theorem projectedSimplex_volume_real {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) :
    volume.real (projectedSimplexMap vertices h '' coordinateSimplex n 1) =
      |(simplexEdgeMatrix vertices).det| / (n.factorial : ℝ) := by
  have hd : LinearMap.det (simplexEdgeEquiv vertices h).toLinearMap = (simplexEdgeMatrix vertices).det :=
    LinearMap.det_toLin' _
  simpa only [projectedSimplexMap, hd] using
    simplexAffineImage_volume_real (simplexEdgeEquiv vertices h) (fun i ↦ vertices 0 i.castSucc)

theorem projectedSimplex_mass_enclosure {n : ℕ} (vertices : Fin (n+1) → Fin (n+1) → ℝ)
    (h : (simplexEdgeMatrix vertices).det ≠ 0) (hsum : ∀ j, ∑ i, vertices j i = 1)
    (c ρ : Fin (n+1) → ℝ) {R scale : ℝ} (N : ℕ) (hc : ∀ i, 0 < c i) (hR : 0 ≤ R) (hR₁ : R < 1)
    (hvertex : ∀ j i, |1-vertices j i/c i| ≤ ρ i) (hle : ∀ i, ρ i ≤ R)
    (hq₁ : (((N+(n+1):ℕ):ℝ)/((N+1:ℕ):ℝ))*R < 1) (hs : 0 < scale)
    {nodes : List (RationalSimplexNode n)} (hnodes : checkSimplexNodes nodes = true)
    (hmom : checkSimplexMoments nodes (N-1) = true) :
    let approx := simplexFloorEstimate vertices nodes scale
    let error := simplexErrorBudget nodes c ρ N R scale
    let vol := |(simplexEdgeMatrix vertices).det|/(n.factorial:ℝ)
    let mass := ∫ y in projectedSimplexMap vertices h '' coordinateSimplex n 1, ∏ i, (completeProjectedPoint y i)⁻¹
    ((max 0 ⌊(approx-error)*vol*scale⌋:ℤ):ℝ)/scale ≤ mass ∧
    mass ≤ ((⌈(approx+error)*vol*scale⌉:ℤ):ℝ)/scale := by
  dsimp only
  rw [projectedSimplex_mass_eq vertices h hsum,mul_comm (|(simplexEdgeMatrix vertices).det|/(n.factorial:ℝ))]
  exact simplexReciprocalMass_enclosure (by omega) vertices c ρ N hc hR hR₁ hvertex hle hq₁ (by positivity)
    hs hnodes hmom

#print axioms projectedSimplexMap_apply
#print axioms projectedSimplex_mass_eq
#print axioms projectedSimplex_isCompact
#print axioms projectedSimplex_volume_real
#print axioms projectedSimplex_mass_enclosure

end
end GoldbachT12.T12
