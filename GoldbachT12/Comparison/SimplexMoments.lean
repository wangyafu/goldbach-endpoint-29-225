import GoldbachT12.Comparison.PolynomialBeta
import GoldbachT12.Comparison.SimplexSlices
import Mathlib.Data.Nat.Factorial.NatCast

/-! Exact Lebesgue and normalized monomial moments on a coordinate simplex. -/

open MeasureTheory Set
open scoped BigOperators Interval ENNReal

namespace GoldbachT12.T12

theorem integral_simplexMonomial (n : ℕ) (a : Fin n → ℕ) (b : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in coordinateSimplex n R, simplexMonomial a b R x) =
      R^(n+b+∑ i, a i) * ((∏ i, ((a i).factorial:ℝ))*b.factorial) /
        ((n+b+∑ i, a i).factorial:ℝ) := by
  induction n generalizing R with
  | zero =>
    have hS : coordinateSimplex 0 R = Set.univ := by ext x; simp [coordinateSimplex,hR]
    have hμ : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by rw [volume_pi,Measure.pi_empty_univ]
    simp [simplexMonomial,hS,Measure.real,hμ,Nat.factorial_ne_zero]
  | succ n ih =>
    let d : ℕ := n+b+∑ i : Fin n, a i.succ
    let c : ℝ := ((∏ i : Fin n, ((a i.succ).factorial:ℝ))*b.factorial)/(d.factorial:ℝ)
    rw [integral_simplexMonomial_slice a b hR]
    have he : (∫ t in (0:ℝ)..R, t^a 0 * ∫ y in coordinateSimplex n (R-t),
        simplexMonomial (fun i ↦ a i.succ) b (R-t) y) =
        ∫ t in (0:ℝ)..R, c*(t^a 0*(R-t)^d) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hR] at ht
      change t^a 0 * (∫ y in coordinateSimplex n (R-t), simplexMonomial (fun i ↦ a i.succ) b (R-t) y) = _
      rw [ih (fun i ↦ a i.succ) (sub_nonneg.mpr ht.2)]
      dsimp only [c,d]
      ring
    rw [he,intervalIntegral.integral_const_mul,integral_polynomialBeta]
    have hd : a 0+d+1 = (n+1)+b+∑ i, a i := by
      dsimp only [d]
      rw [Fin.sum_univ_succ]
      omega
    rw [← hd, Fin.prod_univ_succ]
    dsimp only [c]
    have Hd : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    field_simp

theorem coordinateSimplex_volume_real_of_radius (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (coordinateSimplex n R) = R^n/(n.factorial:ℝ) := by
  simpa [simplexMonomial,setIntegral_const,smul_eq_mul] using
    integral_simplexMonomial n (fun _ ↦ 0) 0 hR

theorem coordinateSimplex_volume_real (n : ℕ) :
    volume.real (coordinateSimplex n 1) = 1/(n.factorial:ℝ) := by
  simpa using coordinateSimplex_volume_real_of_radius n (R := 1) (by norm_num)

noncomputable def normalizedSimplexMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial:ℝ≥0∞) • volume.restrict (coordinateSimplex n 1)

instance normalizedSimplexMeasure_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (normalizedSimplexMeasure n) := by
  constructor
  rw [normalizedSimplexMeasure, Measure.smul_apply, Measure.restrict_apply_univ,smul_eq_mul]
  have hf : volume (coordinateSimplex n 1) ≠ ⊤ := (coordinateSimplex_isCompact n 1).measure_lt_top.ne
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) (by simp)).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one]
  change (n.factorial:ℝ)*volume.real (coordinateSimplex n 1) = 1
  rw [coordinateSimplex_volume_real]
  field_simp

theorem integral_normalized_simplexMonomial (n : ℕ) (a : Fin n → ℕ) (b : ℕ) :
    (∫ x, simplexMonomial a b 1 x ∂normalizedSimplexMeasure n) =
      ((n.factorial:ℝ)*(∏ i, ((a i).factorial:ℝ))*b.factorial) /
        ((n+b+∑ i, a i).factorial:ℝ) := by
  rw [normalizedSimplexMeasure,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    integral_simplexMonomial n a b (by norm_num : (0:ℝ) ≤ 1)]
  simp only [one_pow,one_mul]
  ring

#print axioms integral_simplexMonomial
#print axioms coordinateSimplex_volume_real_of_radius
#print axioms coordinateSimplex_volume_real
#print axioms normalizedSimplexMeasure_isProbabilityMeasure
#print axioms integral_normalized_simplexMonomial

end GoldbachT12.T12
