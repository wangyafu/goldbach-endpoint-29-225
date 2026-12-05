import GoldbachT12.Endpoint.EnergyClosure

/-! The coefficient gap for signed finite products on sum and difference lines. -/

open scoped BigOperators
open MeasureTheory

namespace GoldbachT12.Endpoint

noncomputable section

def physicalProduct {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℤ) (v : κ → ℤ) (a : ι → ℝ) (b : κ → ℝ) (n : ℤ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, if u i + v j = n then a i * b j else 0

def indexedFourier {ι : Type*} (I : Finset ι) (u : ι → ℤ) (a : ι → ℝ) (α : Torus) : ℂ :=
  ∑ i ∈ I, (a i:ℂ) * phase (u i) α

theorem fourierSum_product_coefficient {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℤ) (v : κ → ℤ) (a : ι → ℝ) (b : κ → ℝ) (n : ℤ) :
    (∫ α : Torus, (indexedFourier I u a α * indexedFourier J v b α * phase (-n) α).re ∂haar) =
      physicalProduct I J u v a b n := by
  have hcomplex (i : ι) (j : κ) : Integrable (fun α : Torus ↦
      (a i:ℂ) * b j * phase (u i+v j-n) α) haar :=
    (continuous_const.mul (L15.continuous_phase _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm (i : ι) (j : κ) : Integrable (fun α : Torus ↦
      ((a i:ℂ) * b j * phase (u i+v j-n) α).re) haar := (hcomplex i j).re
  have he (α : Torus) : (indexedFourier I u a α * indexedFourier J v b α * phase (-n) α).re =
      ∑ i ∈ I, ∑ j ∈ J, ((a i:ℂ) * b j * phase (u i+v j-n) α).re := by
    unfold indexedFourier
    rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg, phase_add, phase_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := integral_re (hcomplex i j)
  simp only [RCLike.re_eq_complex_re] at h
  rw [h, integral_const_mul, L15.integral_phase]
  by_cases hline : u i+v j = n
  · simp [hline]
  · have hzero : u i+v j-n ≠ 0 := mt sub_eq_zero.mp hline
    simp [hzero, hline]

/-- The sign of the physical kernel pays only for prime pairs. The separate modeled
coefficient can then force a negative gap in the centered Fourier product. -/
theorem physical_gap_of_comparison {ι κ τ : Type*} (I : Finset ι) (J : Finset κ) (Q : Finset τ)
    (u : ι → ℤ) (v : κ → ℤ) (a model : τ → ι → ℝ) (b : τ → κ → ℝ)
    (P : ι → κ → Prop) [DecidableRel P] (n : ℤ) {B H : ℝ}
    (hpair : ∀ i ∈ I, ∀ j ∈ J, u i+v j = n →
      ∑ l ∈ Q, a l i * b l j ≤ if P i j then B else 0)
    (hmodel : B * (((I ×ˢ J).filter (fun q ↦ u q.1+v q.2 = n ∧ P q.1 q.2)).card:ℝ) + H ≤
      ∑ l ∈ Q, physicalProduct I J u v (model l) (b l) n) :
    coefficientGap Q
        (fun l ↦ indexedFourier I u (fun i ↦ a l i-model l i))
        (fun l ↦ indexedFourier J v (b l)) n ≤ -H := by
  classical
  let S := (I ×ˢ J).filter (fun q ↦ u q.1+v q.2 = n ∧ P q.1 q.2)
  have hcount : (∑ i ∈ I, ∑ j ∈ J, if u i+v j = n then (if P i j then B else 0) else 0) =
      B*(S.card:ℝ) := by
    rw [← Finset.sum_product']
    change (∑ q ∈ I ×ˢ J, if u q.1+v q.2 = n then (if P q.1 q.2 then B else 0) else 0) = _
    simp_rw [← ite_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hupper : (∑ l ∈ Q, physicalProduct I J u v (a l) (b l) n) ≤ B*(S.card:ℝ) := by
    unfold physicalProduct
    rw [Finset.sum_comm]
    rw [← hcount]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    by_cases hij : u i+v j = n
    · simpa only [if_pos hij] using hpair i hi j hj hij
    · simp only [if_neg hij, Finset.sum_const_zero, le_refl]
  have he : coefficientGap Q
        (fun l ↦ indexedFourier I u (fun i ↦ a l i-model l i))
        (fun l ↦ indexedFourier J v (b l)) n =
      (∑ l ∈ Q, physicalProduct I J u v (a l) (b l) n) -
      ∑ l ∈ Q, physicalProduct I J u v (model l) (b l) n := by
    unfold coefficientGap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fourierSum_product_coefficient]
    simp only [physicalProduct, ← Finset.sum_sub_distrib, sub_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split <;> simp_all
  rw [he]
  change B*(S.card:ℝ)+H ≤ _ at hmodel
  linarith only [hupper, hmodel]

#print axioms fourierSum_product_coefficient
#print axioms physical_gap_of_comparison

end
end GoldbachT12.Endpoint
