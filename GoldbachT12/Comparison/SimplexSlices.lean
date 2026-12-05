import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Coordinate slices of the Lebesgue simplex, with the omitted barycentric coordinate. -/

open MeasureTheory Set
open scoped BigOperators Interval

namespace GoldbachT12.T12

def coordinateSimplex (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ R}

theorem coordinateSimplex_isCompact (n : ℕ) (R : ℝ) : IsCompact (coordinateSimplex n R) := by
  have hc : IsClosed (coordinateSimplex n R) := by
    change IsClosed (Ici (0 : Fin n → ℝ) ∩ (fun x ↦ ∑ i, x i) ⁻¹' Iic R)
    exact isClosed_Ici.inter (isClosed_Iic.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i))
  have hT : IsCompact (Icc (0 : Fin n → ℝ) (fun _ ↦ R)) := isCompact_Icc
  refine hT.of_isClosed_subset hc ?_
  intro x hx
  refine ⟨hx.1,fun i ↦ ?_⟩
  exact (Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

def simplexMonomial {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, (x i)^a i)*(R-∑ i, x i)^b

theorem simplexMonomial_continuous {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (R : ℝ) :
    Continuous (simplexMonomial a b R) :=
  (continuous_finsetProd _ (fun i _ ↦ (continuous_apply i).pow (a i))).mul
    ((continuous_const.sub (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))).pow b)

private theorem simplex_cons_mem {n : ℕ} (R t : ℝ) (y : Fin n → ℝ) :
    Fin.cons t y ∈ coordinateSimplex (n+1) R ↔ 0 ≤ t ∧ y ∈ coordinateSimplex n (R-t) := by
  simp only [coordinateSimplex,mem_ofPred_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  · rintro ⟨⟨ht,hy⟩,hs⟩; exact ⟨ht,hy,by linarith only [hs]⟩
  · rintro ⟨ht,hy,hs⟩; exact ⟨⟨ht,hy⟩,by linarith only [hs]⟩

private theorem simplexMonomial_cons {n : ℕ} (a : Fin (n+1) → ℕ) (b : ℕ) (R t : ℝ) (y : Fin n → ℝ) :
    simplexMonomial a b R (Fin.cons t y) = t^a 0 * simplexMonomial (fun i ↦ a i.succ) b (R-t) y := by
  simp only [simplexMonomial,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_add_eq_sub_sub,mul_assoc]

theorem integral_simplexMonomial_slice {n : ℕ} (a : Fin (n+1) → ℕ) (b : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in coordinateSimplex (n+1) R, simplexMonomial a b R x) =
      ∫ t in (0:ℝ)..R, t^a 0 * ∫ y in coordinateSimplex n (R-t),
        simplexMonomial (fun i ↦ a i.succ) b (R-t) y := by
  let S := coordinateSimplex (n+1) R
  let f := S.indicator (simplexMonomial a b R)
  have hS : IsCompact S := coordinateSimplex_isCompact ..
  have hfi : IntegrableOn (simplexMonomial a b R) S volume :=
    (simplexMonomial_continuous a b R).continuousOn.integrableOn_compact hS
  have hf : Integrable f volume := hfi.integrable_indicator hS.measurableSet
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm _
  have heval (t : ℝ) (y : Fin n → ℝ) : e (t,y) = Fin.cons t y := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hfe : Integrable (f ∘ e) volume :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← integral_indicator hS.measurableSet, ← he.integral_comp' f]
  rw [Measure.volume_eq_prod] at hfe ⊢
  rw [integral_prod (fun x ↦ f (e x)) hfe, intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have havoid : ∀ᵐ t : ℝ ∂volume, t ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [havoid] with t ht0
  by_cases ht : t ∈ Ioc 0 R
  · rw [indicator_of_mem ht]
    have hfun : (fun y ↦ f (e (t,y))) = (coordinateSimplex n (R-t)).indicator
        (fun y ↦ t^a 0*simplexMonomial (fun i ↦ a i.succ) b (R-t) y) := by
      funext y
      rw [heval]
      change S.indicator (simplexMonomial a b R) (Fin.cons t y) = _
      by_cases hy : y ∈ coordinateSimplex n (R-t)
      · rw [indicator_of_mem ((simplex_cons_mem R t y).mpr ⟨ht.1.le,hy⟩),indicator_of_mem hy]
        exact simplexMonomial_cons a b R t y
      · rw [indicator_of_notMem (fun h ↦ hy ((simplex_cons_mem R t y).mp h).2),indicator_of_notMem hy]
    rw [hfun,integral_indicator (coordinateSimplex_isCompact n (R-t)).measurableSet,integral_const_mul]
  · rw [indicator_of_notMem ht]
    have hfun : (fun y ↦ f (e (t,y))) = 0 := by
      funext y
      rw [heval]
      apply indicator_of_notMem
      intro hy
      obtain ⟨htl,hy₁,hy₂⟩ := (simplex_cons_mem R t y).mp hy
      have hy₀ : 0 ≤ ∑ i, y i := Finset.sum_nonneg (fun i _ ↦ hy₁ i)
      exact ht ⟨htl.lt_of_ne (Ne.symm ht0),by linarith only [hy₀,hy₂]⟩
    rw [hfun]
    simp

#print axioms coordinateSimplex_isCompact
#print axioms integral_simplexMonomial_slice

end GoldbachT12.T12
