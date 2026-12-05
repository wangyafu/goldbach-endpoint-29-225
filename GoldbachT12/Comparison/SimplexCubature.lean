import GoldbachT12.Comparison.SimplexMoments
import GoldbachT12.Comparison.HomogeneousRatio
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order

/-! A rational monomial test certifies cubature for every polynomial of the prescribed degree. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace GoldbachT12.T12

def barycentric {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (x : Fin n → 𝕜) : Fin (n+1) → 𝕜 :=
  Fin.cons (1-∑ i, x i) x

def rationalSimplexMoment {n : ℕ} (a : Fin (n+1) → ℕ) : ℚ :=
  (n.factorial:ℚ)*(∏ i, ((a i).factorial:ℚ))/((n+∑ i, a i).factorial:ℚ)

theorem integral_barycentric_powerMonomial {n : ℕ} (a : Fin (n+1) → ℕ) :
    (∫ x, powerMonomial (barycentric x) a ∂normalizedSimplexMeasure n) = (rationalSimplexMoment a:ℝ) := by
  have he (x : Fin n → ℝ) : powerMonomial (barycentric x) a =
      simplexMonomial (fun i ↦ a i.succ) (a 0) 1 x := by
    simp only [powerMonomial,barycentric,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,simplexMonomial,mul_comm]
  simp_rw [he]
  rw [integral_normalized_simplexMonomial]
  simp only [rationalSimplexMoment,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_prod,
    Fin.prod_univ_succ,Fin.sum_univ_succ,add_assoc]
  ring

structure RationalSimplexNode (n : ℕ) where
  point : Fin n → ℚ
  weight : ℚ

def cubatureMoment {n : ℕ} (nodes : List (RationalSimplexNode n)) (a : Fin (n+1) → ℕ) : ℚ :=
  (nodes.map (fun v ↦ v.weight * ∏ i, (barycentric v.point i)^a i)).sum

def checkSimplexMoments {n : ℕ} (nodes : List (RationalSimplexNode n)) (degree : ℕ) : Bool :=
  (List.range (degree+1)).all (fun j ↦ (List.Nat.antidiagonalTuple (n+1) j).all
    (fun a ↦ decide (cubatureMoment nodes a = rationalSimplexMoment a)))

def checkSimplexNodes {n : ℕ} (nodes : List (RationalSimplexNode n)) : Bool :=
  nodes.all (fun v ↦ (List.finRange n).all (fun i ↦ decide (0 ≤ v.point i)) && decide (∑ i, v.point i ≤ 1))

theorem checkSimplexNodes_sound {n : ℕ} {nodes : List (RationalSimplexNode n)}
    (h : checkSimplexNodes nodes = true) (i : Fin nodes.length) :
    (fun j ↦ (nodes[i.val].point j:ℝ)) ∈ coordinateSimplex n 1 := by
  have h' := List.all_eq_true.mp h _ (List.getElem_mem i.isLt)
  rw [Bool.and_eq_true] at h'
  obtain ⟨hl,hu⟩ := h'
  have hsum : ∑ j, nodes[i.val].point j ≤ 1 := of_decide_eq_true hu
  refine ⟨fun j ↦ ?_,?_⟩
  · have hj : 0 ≤ nodes[i.val].point j := of_decide_eq_true (List.all_eq_true.mp hl j (by simp))
    change 0 ≤ (nodes[i.val].point j:ℝ)
    exact_mod_cast hj
  · change (∑ j, (nodes[i.val].point j:ℝ)) ≤ 1
    exact_mod_cast hsum

theorem checkSimplexMoments_sound {n degree : ℕ} {nodes : List (RationalSimplexNode n)}
    (h : checkSimplexMoments nodes degree = true) (a : Fin (n+1) → ℕ) (ha : ∑ i, a i ≤ degree) :
    cubatureMoment nodes a = rationalSimplexMoment a := by
  have hj : (∑ i, a i) ∈ List.range (degree+1) := List.mem_range.mpr (Nat.lt_succ_of_le ha)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ hj) a
    (List.Nat.mem_antidiagonalTuple.mpr rfl))

theorem integrableOn_normalizedSimplex_of_continuousOn {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (coordinateSimplex n 1)) : Integrable f (normalizedSimplexMeasure n) := by
  unfold normalizedSimplexMeasure
  rw [integrable_smul_measure (by exact_mod_cast Nat.factorial_ne_zero n) (ENNReal.natCast_ne_top _)]
  exact hf.integrableOn_compact (coordinateSimplex_isCompact ..)

private theorem continuous_powerMonomial_barycentric {n : ℕ} (a : Fin (n+1) → ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ powerMonomial (barycentric x) a) := by
  simp only [powerMonomial,barycentric,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  exact ((continuous_const.sub (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))).pow _).mul
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow _)

private theorem cast_barycentric {n : ℕ} (x : Fin n → ℚ) (i : Fin (n+1)) :
    ((barycentric x i:ℚ):ℝ) = barycentric (fun j ↦ (x j:ℝ)) i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [barycentric,Rat.cast_sum]
  · rfl

private theorem cubatureMoment_real {n : ℕ} (nodes : List (RationalSimplexNode n)) (a : Fin (n+1) → ℕ) :
    (cubatureMoment nodes a:ℝ) = ∑ i : Fin nodes.length,
      (nodes[i.val].weight:ℝ)*powerMonomial (barycentric (fun j ↦ (nodes[i.val].point j:ℝ))) a := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map nodes
    (fun v ↦ (v.weight:ℝ)*powerMonomial (barycentric (fun j ↦ (v.point j:ℝ))) a)]
  simp only [cubatureMoment,Rat.cast_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply,Rat.cast_mul,Rat.cast_prod,Rat.cast_pow,cast_barycentric,powerMonomial]

theorem eval_barycentric_expand {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (barycentric x) P =
      ∑ a ∈ P.support, MvPolynomial.coeff a P * powerMonomial (barycentric x) a := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,MvPolynomial.eval_monomial,powerMonomial]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.prod_fintype a _ (fun _ ↦ pow_zero _)]

theorem continuous_eval_barycentric {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval (barycentric x) P) := by
  simp_rw [eval_barycentric_expand]
  exact continuous_finsetSum _ (fun a _ ↦ continuous_const.mul (continuous_powerMonomial_barycentric a))

theorem integral_simplexPolynomial_eq_cubature {n degree : ℕ} {nodes : List (RationalSimplexNode n)}
    (h : checkSimplexMoments nodes degree = true) (P : MvPolynomial (Fin (n+1)) ℝ)
    (hP : P.totalDegree ≤ degree) :
    (∫ x, MvPolynomial.eval (barycentric x) P ∂normalizedSimplexMeasure n) =
      ∑ i : Fin nodes.length, (nodes[i.val].weight:ℝ)*
        MvPolynomial.eval (barycentric (fun j ↦ (nodes[i.val].point j:ℝ))) P := by
  simp_rw [eval_barycentric_expand,Finset.mul_sum]
  let f (a : Fin (n+1) →₀ ℕ) (x : Fin n → ℝ) := MvPolynomial.coeff a P * powerMonomial (barycentric x) a
  change (∫ x, ∑ a ∈ P.support, f a x ∂normalizedSimplexMeasure n) = _
  have hf (a : Fin (n+1) →₀ ℕ) : Integrable (f a) (normalizedSimplexMeasure n) :=
    (integrableOn_normalizedSimplex_of_continuousOn (continuous_powerMonomial_barycentric a).continuousOn).const_mul _
  rw [integral_finsetSum _ (fun a _ ↦ hf a),Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hd : ∑ i, a i ≤ degree := by
    have h' := (MvPolynomial.le_totalDegree ha).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h'
    exact h'
  have hm := congrArg (fun z : ℚ ↦ (z:ℝ)) (checkSimplexMoments_sound h a hd)
  rw [cubatureMoment_real,← integral_barycentric_powerMonomial a] at hm
  rw [show f a = fun x ↦ MvPolynomial.coeff a P * powerMonomial (barycentric x) a by rfl,
    integral_const_mul,← hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

#print axioms integral_barycentric_powerMonomial
#print axioms checkSimplexNodes_sound
#print axioms checkSimplexMoments_sound
#print axioms integral_simplexPolynomial_eq_cubature

end GoldbachT12.T12
