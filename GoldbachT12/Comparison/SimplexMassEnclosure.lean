import GoldbachT12.Comparison.SimplexDensity
import GoldbachT12.Comparison.CubatureError

/-! A mass interval from degree-checked cubature and outward-rounded node values. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GoldbachT12.T12

def simplexFloorEstimate {K : Type*} [Field K] [LinearOrder K] [FloorRing K] {n k : ℕ}
    (vertices : Fin (n+1) → Fin k → K) (nodes : List (RationalSimplexNode n)) (scale : K) : K :=
  ∑ i : Fin nodes.length, (nodes[i.val].weight:K) *
    ((⌊scale * simplexReciprocalDensity vertices (fun j ↦ (nodes[i.val].point j:K))⌋:ℤ):K)/scale

def simplexErrorBudget {K : Type*} [Field K] [LinearOrder K] {n k : ℕ}
    (nodes : List (RationalSimplexNode n)) (c ρ : Fin k → K) (N : ℕ) (R scale : K) : K :=
  let W := ∑ i : Fin nodes.length, |(nodes[i.val].weight:K)|
  (1+W)*((∏ i, (c i)⁻¹)*(completeHomogeneous ρ N/(1-(((N+k:ℕ):K)/((N+1:ℕ):K))*R))) + W*scale⁻¹

noncomputable section

theorem simplexReciprocalMass_enclosure {n k : ℕ} (hk : 1 ≤ k) (vertices : Fin (n+1) → Fin k → ℝ)
    (c ρ : Fin k → ℝ) {R vol scale : ℝ} (N : ℕ) (hc : ∀ i, 0 < c i) (hR : 0 ≤ R) (hR₁ : R < 1)
    (hvertex : ∀ j i, |1-vertices j i/c i| ≤ ρ i) (hle : ∀ i, ρ i ≤ R)
    (hq₁ : (((N+k:ℕ):ℝ)/((N+1:ℕ):ℝ))*R < 1) (hv : 0 ≤ vol) (hs : 0 < scale)
    {nodes : List (RationalSimplexNode n)} (hnodes : checkSimplexNodes nodes = true)
    (hmom : checkSimplexMoments nodes (N-1) = true) :
    let approx := simplexFloorEstimate vertices nodes scale
    let error := simplexErrorBudget nodes c ρ N R scale
    let mass := ∫ x, simplexReciprocalDensity vertices x ∂normalizedSimplexMeasure n
    ((max 0 ⌊(approx-error)*vol*scale⌋:ℤ):ℝ)/scale ≤ mass*vol ∧
    mass*vol ≤ ((⌈(approx+error)*vol*scale⌉:ℤ):ℝ)/scale := by
  let f := simplexReciprocalDensity vertices
  let P := densityTruncation vertices c N
  let eval (x : Fin n → ℝ) := MvPolynomial.eval (barycentric x) P
  let node (i : Fin nodes.length) (j : Fin n) := (nodes[i.val].point j:ℝ)
  let w (i : Fin nodes.length) := (nodes[i.val].weight:ℝ)
  let rounded (i : Fin nodes.length) := ((⌊scale*f (node i)⌋:ℤ):ℝ)/scale
  let ε := (∏ i, (c i)⁻¹)*(completeHomogeneous ρ N/(1-(((N+k:ℕ):ℝ)/((N+1:ℕ):ℝ))*R))
  let μ := normalizedSimplexMeasure n
  have hpositive (j : Fin (n+1)) (i : Fin k) : 0 < vertices j i := by
    have h := (abs_le.mp (hvertex j i)).2
    have h' : 0 < vertices j i/c i := by linarith only [h, hle i, hR₁]
    exact (div_pos_iff_of_pos_right (hc i)).mp h'
  have hf : Integrable f μ := simplexReciprocalDensity_integrable vertices hpositive
  have hp : Integrable eval μ :=
    integrableOn_normalizedSimplex_of_continuousOn (continuous_eval_barycentric P).continuousOn
  have hμ : ∀ᵐ x ∂μ, x ∈ coordinateSimplex n 1 := by
    change ∀ᵐ x ∂(n.factorial:ℝ≥0∞) • volume.restrict (coordinateSimplex n 1), x ∈ coordinateSimplex n 1
    exact (ae_restrict_mem (coordinateSimplex_isCompact n 1).measurableSet).filter_mono (Measure.ae_smul_measure_le _)
  have herr {x : Fin n → ℝ} (hx : x ∈ coordinateSimplex n 1) : |f x-eval x| ≤ ε :=
    densityTruncation_error hk vertices c ρ N hc hR hR₁ hvertex hle hq₁ hx
  have hnode (i : Fin nodes.length) : node i ∈ coordinateSimplex n 1 := checkSimplexNodes_sound hnodes i
  have hpolyExact : ∫ x, eval x ∂μ = ∑ i, w i*eval (node i) :=
    integral_simplexPolynomial_eq_cubature hmom P (densityTruncation_degree vertices c N)
  have htotal := signed_cubature_error_ae μ hf hp Finset.univ node w rounded (hμ.mono fun _ hx ↦ herr hx)
    (fun i _ ↦ herr (hnode i)) hpolyExact (fun i _ ↦ floor_node_error hs (f (node i)))
  have hmass : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae <|
    hμ.mono fun _ hx ↦ simplexReciprocalDensity_nonneg vertices (fun j i ↦ (hpositive j i).le) hx
  have he : (∑ i, w i * rounded i) = simplexFloorEstimate vertices nodes scale := by
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc ..).symm
  rw [he] at htotal
  exact cubature_outward_grid hmass hv hs htotal

#print axioms simplexReciprocalMass_enclosure

end
end GoldbachT12.T12
