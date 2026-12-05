import GoldbachT12.Comparison.SimplexCubature
import GoldbachT12.Comparison.HomogeneousTail
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The affine pullback of the reciprocal density and its degree-bounded polynomial. -/

open MeasureTheory Set Finset.Nat
open scoped BigOperators

namespace GoldbachT12.T12

def affineSimplexCoordinate {K : Type*} [Ring K] {n k : ℕ}
    (vertices : Fin (n+1) → Fin k → K) (i : Fin k) (x : Fin n → K) : K :=
  ∑ j, barycentric x j * vertices j i

def simplexReciprocalDensity {K : Type*} [Field K] {n k : ℕ}
    (vertices : Fin (n+1) → Fin k → K) (x : Fin n → K) : K :=
  ∏ i, (affineSimplexCoordinate vertices i x)⁻¹

noncomputable section

theorem barycentric_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) (j : Fin (n+1)) :
    0 ≤ barycentric x j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa only [barycentric,Fin.cons_zero] using sub_nonneg.mpr hx.2
  · exact hx.1 i

theorem barycentric_sum {n : ℕ} (x : Fin n → ℝ) : ∑ j, barycentric x j = 1 := by
  simp [barycentric,Fin.sum_univ_succ]

theorem affineSimplexCoordinate_mem_Icc {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (i : Fin k)
    {lo hi : ℝ} (h : ∀ j, vertices j i ∈ Icc lo hi) {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) :
    affineSimplexCoordinate vertices i x ∈ Icc lo hi := by
  have he (r : ℝ) : ∑ j, barycentric x j*r = r := by rw [← Finset.sum_mul,barycentric_sum,one_mul]
  constructor
  · rw [← he lo]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j).1 (barycentric_nonneg hx j)
  · rw [← he hi]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j).2 (barycentric_nonneg hx j)

theorem affineSimplexCoordinate_relative {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (i : Fin k)
    {c ρ : ℝ} (hc : 0 < c) (h : ∀ j, |1-vertices j i/c| ≤ ρ)
    {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) :
    |1-affineSimplexCoordinate vertices i x/c| ≤ ρ := by
  have h' (j : Fin (n+1)) : vertices j i ∈ Icc ((1-ρ)*c) ((1+ρ)*c) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (h j)
    refine ⟨(le_div_iff₀ hc).mp (by linarith only [hu]),(div_le_iff₀ hc).mp (by linarith only [hl])⟩
  obtain ⟨hl,hu⟩ := affineSimplexCoordinate_mem_Icc vertices i h' hx
  have hl' := (le_div_iff₀ hc).mpr hl
  have hu' := (div_le_iff₀ hc).mpr hu
  exact abs_le.mpr ⟨by linarith only [hu'],by linarith only [hl']⟩

theorem midpoint_relative_bound {lo hi x : ℝ} (hlo : 0 < lo) (hx : x ∈ Icc lo hi) :
    |1-x/((lo+hi)/2)| ≤ (hi-lo)/(hi+lo) := by
  have hpos : 0 < lo+hi := by linarith only [hlo,hx.1,hx.2]
  rw [show 1-x/((lo+hi)/2) = (lo+hi-2*x)/(lo+hi) by field_simp,
    abs_div,abs_of_pos hpos,add_comm hi lo,div_le_div_iff_of_pos_right hpos]
  exact abs_le.mpr ⟨by linarith only [hx.2],by linarith only [hx.1]⟩

theorem simplexReciprocalDensity_nonneg {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ)
    (h : ∀ j i, 0 ≤ vertices j i) {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) :
    0 ≤ simplexReciprocalDensity vertices x :=
  Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr <|
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (barycentric_nonneg hx j) (h j i)

theorem simplexReciprocalDensity_integrable {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ)
    (h : ∀ j i, 0 < vertices j i) : Integrable (simplexReciprocalDensity vertices) (normalizedSimplexMeasure n) := by
  apply integrableOn_normalizedSimplex_of_continuousOn
  have hcont : Continuous (barycentric (𝕜 := ℝ) (n := n)) := by
    apply continuous_pi fun j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · change Continuous (fun x : Fin n → ℝ ↦ 1-∑ i, x i)
      exact continuous_const.sub (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))
    · exact continuous_apply i
  refine continuousOn_finsetProd _ (fun i _ ↦ ?_)
  have hc : Continuous (affineSimplexCoordinate vertices i) :=
    continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp hcont).mul continuous_const
  refine hc.continuousOn.inv₀ fun x hx ↦ ?_
  have h' (j : Fin (n+1)) : 0 ≤ barycentric x j*vertices j i :=
    mul_nonneg (barycentric_nonneg hx j) (h j i).le
  have hs := barycentric_sum x
  have hpos : ∃ j, 0 < barycentric x j := by
    by_contra! hn
    have hp : (∑ j, barycentric x j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hn j
    linarith only [hs,hp]
  obtain ⟨j,hj⟩ := hpos
  exact ((mul_pos hj (h j i)).trans_le (Finset.single_le_sum (fun l _ ↦ h' l) (Finset.mem_univ j))).ne'

private def coordinatePolynomial {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (i : Fin k) :
    MvPolynomial (Fin (n+1)) ℝ := ∑ j, MvPolynomial.C (vertices j i)*MvPolynomial.X j

private def relativePolynomial {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k) :
    MvPolynomial (Fin (n+1)) ℝ := 1 - MvPolynomial.C ((c i)⁻¹)*coordinatePolynomial vertices i

def densityTruncation {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (c : Fin k → ℝ) (N : ℕ) :
    MvPolynomial (Fin (n+1)) ℝ := MvPolynomial.C (∏ i, (c i)⁻¹) *
      ∑ r ∈ Finset.range N, ∑ e ∈ antidiagonalTuple k r, ∏ i, (relativePolynomial vertices c i)^e i

theorem densityTruncation_degree {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ) (c : Fin k → ℝ) (N : ℕ) :
    (densityTruncation vertices c N).totalDegree ≤ N-1 := by
  have hcoord (i : Fin k) : (coordinatePolynomial vertices i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul ..).trans_eq (by simp)
  have hrel (i : Fin k) : (relativePolynomial vertices c i).totalDegree ≤ 1 := by
    unfold relativePolynomial
    refine (MvPolynomial.totalDegree_sub ..).trans ?_
    rw [MvPolynomial.totalDegree_one,zero_max]
    exact (MvPolynomial.totalDegree_mul ..).trans (by simpa using hcoord i)
  unfold densityTruncation
  refine (MvPolynomial.totalDegree_mul ..).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun r hr ↦ MvPolynomial.totalDegree_finsetSum_le fun e he ↦ ?_
  refine (MvPolynomial.totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ i, e i := Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow ..).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (e i) (hrel i))
    _ = r := mem_antidiagonalTuple.mp he
    _ ≤ N-1 := by have h := Finset.mem_range.mp hr; omega

theorem densityTruncation_eval {n k : ℕ} (vertices : Fin (n+1) → Fin k → ℝ)
    (c : Fin k → ℝ) (N : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval (barycentric x) (densityTruncation vertices c N) =
      (∏ i, (c i)⁻¹)* ∑ r ∈ Finset.range N,
        completeHomogeneous (fun i ↦ 1-affineSimplexCoordinate vertices i x/c i) r := by
  have hcoord (i : Fin k) : MvPolynomial.eval (barycentric x) (coordinatePolynomial vertices i) =
      affineSimplexCoordinate vertices i x := by
    simp only [coordinatePolynomial,affineSimplexCoordinate,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (vertices j i) (barycentric x j)
  have he (i : Fin k) : MvPolynomial.eval (barycentric x) (relativePolynomial vertices c i) =
      1-affineSimplexCoordinate vertices i x/c i := by
    simp only [relativePolynomial,map_sub,map_one,map_mul,MvPolynomial.eval_C,hcoord,div_eq_mul_inv]
    rw [mul_comm ((c i)⁻¹)]
  simp only [densityTruncation, map_mul, MvPolynomial.eval_C, map_sum,map_prod,map_pow,he,
    completeHomogeneous,powerMonomial]

theorem densityTruncation_error {n k : ℕ} (hk : 1 ≤ k) (vertices : Fin (n+1) → Fin k → ℝ)
    (c ρ : Fin k → ℝ) {R : ℝ} (N : ℕ) (hc : ∀ i, 0 < c i) (hR : 0 ≤ R) (hR₁ : R < 1)
    (hvertex : ∀ j i, |1-vertices j i/c i| ≤ ρ i) (hle : ∀ i, ρ i ≤ R)
    (hq₁ : (((N+k:ℕ):ℝ)/((N+1:ℕ):ℝ))*R < 1) {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) :
    |simplexReciprocalDensity vertices x - MvPolynomial.eval (barycentric x) (densityTruncation vertices c N)| ≤
      (∏ i, (c i)⁻¹)*(completeHomogeneous ρ N / (1-(((N+k:ℕ):ℝ)/((N+1:ℕ):ℝ))*R)) := by
  let u (i : Fin k) := 1-affineSimplexCoordinate vertices i x/c i
  have hu (i : Fin k) : |u i| ≤ ρ i := affineSimplexCoordinate_relative vertices i (hc i) (fun j ↦ hvertex j i) hx
  have he : simplexReciprocalDensity vertices x = (∏ i, (c i)⁻¹)*(∏ i, (1-u i)⁻¹) := by
    unfold simplexReciprocalDensity
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv]
    congr 1
    dsimp only [u]
    field_simp [(hc i).ne']
    ring
  rw [he,densityTruncation_eval,← mul_sub,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hc i)).le)]
  exact mul_le_mul_of_nonneg_left (inverse_product_total_degree_error hk hR hR₁ hu hle N hq₁)
    (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hc i)).le)

#print axioms affineSimplexCoordinate_mem_Icc
#print axioms midpoint_relative_bound
#print axioms simplexReciprocalDensity_integrable
#print axioms densityTruncation_degree
#print axioms densityTruncation_error

end
end GoldbachT12.T12
