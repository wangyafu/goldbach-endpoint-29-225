import GoldbachB1.FewSumsGap
import GoldbachT12.Endpoint.PhysicalComparison

/-! Reindex the signed physical kernel with its original left and right slots. -/

open Finset

namespace GoldbachT12.B1

open Endpoint L16

noncomputable section

private theorem physicalProduct_nat_sum (N n : ℕ) (a b : ℕ → ℝ) :
    physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) a b n =
      ∑ p ∈ Icc 1 n, if p ≤ N ∧ p < n ∧ n - p ≤ N then a p * b (n - p) else 0 := by
  have hrow (p : ℕ) : (∑ q ∈ Icc 1 N, if (p : ℤ) + (q : ℤ) = (n : ℤ) then a p * b q else 0) =
      if p < n ∧ n - p ≤ N then a p * b (n - p) else 0 := by
    by_cases h : p < n ∧ n - p ≤ N
    · rw [if_pos h, sum_eq_single_of_mem (n - p) (mem_Icc.mpr ⟨by omega, h.2⟩)]
      · exact if_pos (by omega)
      · intro q _ hne
        exact if_neg (fun hsum ↦ hne (by omega))
    · rw [if_neg h]
      refine sum_eq_zero fun q hq ↦ if_neg fun he ↦ h ?_
      obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
      exact ⟨by omega, by omega⟩
  have hset : (Icc 1 N).filter (fun p ↦ p < n ∧ n - p ≤ N) =
      (Icc 1 n).filter (fun p ↦ p ≤ N ∧ p < n ∧ n - p ≤ N) := by
    ext p
    simp only [mem_filter, mem_Icc]
    omega
  simp only [physicalProduct, hrow]
  rw [← sum_filter, hset, sum_filter]

theorem physicalProduct_nat_convolution (N n : ℕ) (a b : ℕ → ℝ) :
    physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) a b n =
      ∑ p ∈ (Icc 1 N).filter (fun p ↦ p < n ∧ n - p ≤ N), a p * b (n - p) := by
  have hset : (Icc 1 n).filter (fun p ↦ p ≤ N ∧ p < n ∧ n - p ≤ N) =
      (Icc 1 N).filter (fun p ↦ p < n ∧ n - p ≤ N) := by
    ext p
    simp only [mem_filter, mem_Icc]
    omega
  rw [physicalProduct_nat_sum, ← sum_filter, hset]

theorem physicalProduct_nat_swap (N n : ℕ) (a b : ℕ → ℝ) :
    physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) a b n =
      physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) b a n := by
  unfold physicalProduct
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  rw [add_comm (q : ℤ) (p : ℤ), mul_comm (a q) (b p)]

theorem physicalProduct_const_mul_left {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℤ) (v : κ → ℤ) (a : ι → ℝ) (b : κ → ℝ) (c : ℝ) (n : ℤ) :
    physicalProduct I J u v (fun i ↦ c * a i) b n = c * physicalProduct I J u v a b n := by
  unfold physicalProduct
  simp only [mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by split <;> simp_all [mul_assoc]

private theorem physicalProduct_nat_oriented_sum (N n : ℕ) (a b : ℕ → ℝ) (swap : Bool) :
    physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) a b n =
      ∑ p ∈ Icc 1 n, if p ≤ N ∧ p < n ∧ n - p ≤ N then
        (if swap then b p * a (n - p) else a p * b (n - p)) else 0 := by
  cases swap
  · simpa only [Bool.false_eq_true, if_false] using physicalProduct_nat_sum N n a b
  · rw [physicalProduct_nat_swap N n a b]
    simpa only [if_true] using physicalProduct_nat_sum N n b a

private theorem finiteTransform_real_eq_indexed (N : ℕ) (w : ℕ → ℝ) :
    finiteTransform N (fun n ↦ (w n : ℂ)) = indexedFourier (Icc 1 N) (fun n : ℕ ↦ (n : ℤ)) w := by
  have he : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold finiteTransform indexedFourier
  rw [he]

theorem finiteTransform_eq_of_support_le {U V : ℕ} (hUV : U ≤ V) (w : ℕ → ℂ)
    (h : ∀ n, U < n → n ≤ V → w n = 0) : finiteTransform V w = finiteTransform U w := by
  funext α
  unfold finiteTransform
  symm
  refine sum_subset (fun n hn ↦ mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hUV⟩) ?_
  intro n hn hnU
  have hn' := mem_Ioc.mp hn
  have hnU' : U < n := lt_of_not_ge fun hle ↦ hnU (mem_Ioc.mpr ⟨hn'.1, hle⟩)
  rw [h n hnU' hn'.2, zero_mul]

private theorem coefficientGap_eq_nat_physical_sub {ι : Type*} [Fintype ι]
    (N n : ℕ) (a m b : ι → ℕ → ℝ) :
    coefficientGap univ (fun i ↦ finiteTransform N (fun p ↦ ((a i p - m i p : ℝ) : ℂ)))
      (fun i ↦ finiteTransform N (fun p ↦ (b i p : ℂ))) n =
      (∑ i, physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) (a i) (b i) n) -
      (∑ i, physicalProduct (Icc 1 N) (Icc 1 N) (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) (m i) (b i) n) := by
  simp only [finiteTransform_real_eq_indexed]
  unfold coefficientGap
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [fourierSum_product_coefficient]
  simp only [physicalProduct, ← sum_sub_distrib, sub_mul]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  split <;> simp_all

/-- The two orientations can be combined on the original ordered prime
pairs, then the model is subtracted in the common Fourier convention. -/
theorem exists_fewSums_fourierGap {ι : Type*} [Fintype ι] {M margin : ℝ}
    (hM : 0 ≤ M) (hm : 0 < margin) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ {X n : ℕ}, 2 ≤ X → (n : ℤ) ∈ fewSums X threshold →
      ∀ (N : ℕ) (swap : ι → Bool) (a m b : ι → ℕ → ℝ),
        (∀ p q : ℕ, ¬ (p.Prime ∧ q.Prime) →
          (∑ i, if swap i then b i p * a i q else a i p * b i q) ≤ 0) →
        (∀ p q : ℕ, p.Prime → q.Prime →
          (∑ i, if swap i then b i p * a i q else a i p * b i q) ≤ M * Real.log n ^ 2) →
        margin * X ≤ (∑ i, physicalProduct (Icc 1 N) (Icc 1 N)
          (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) (m i) (b i) n) →
        coefficientGap univ (fun i ↦ finiteTransform N (fun p ↦ ((a i p - m i p : ℝ) : ℂ)))
          (fun i ↦ finiteTransform N (fun p ↦ (b i p : ℂ))) n ≤ -(margin / 2) * X := by
  obtain ⟨threshold, hthreshold, h⟩ := exists_fewSums_centered_gap hM hm
  refine ⟨threshold, hthreshold, ?_⟩
  intro X n hX hn N swap a m b hOff hPrime hModel
  let K (p q : ℕ) := if p ≤ N ∧ 0 < q ∧ q ≤ N then
    ∑ i, if swap i then b i p * a i q else a i p * b i q else 0
  have hUpper : (∑ i, physicalProduct (Icc 1 N) (Icc 1 N)
      (fun p : ℕ ↦ (p : ℤ)) (fun p : ℕ ↦ (p : ℤ)) (a i) (b i) n) =
      ∑ p ∈ Icc 1 n, K p (n - p) := by
    have hi (i : ι) := physicalProduct_nat_oriented_sum N n (a i) (b i) (swap i)
    simp_rw [hi]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    have he : (p ≤ N ∧ p < n ∧ n - p ≤ N) ↔ (p ≤ N ∧ 0 < n - p ∧ n - p ≤ N) := by omega
    simp only [he, K]
    split_ifs <;> simp
  rw [coefficientGap_eq_nat_physical_sub, hUpper]
  refine h hX hn K _ (fun p _ hp ↦ ?_) (fun p _ hp hq ↦ ?_) hModel
  · dsimp only [K]
    split_ifs
    · exact hOff _ _ hp
    · exact le_rfl
  · dsimp only [K]
    split_ifs
    · exact hPrime _ _ hp hq
    · exact mul_nonneg hM (sq_nonneg _)

#print axioms finiteTransform_eq_of_support_le
#print axioms physicalProduct_nat_convolution
#print axioms physicalProduct_const_mul_left
#print axioms exists_fewSums_fourierGap

end

end GoldbachT12.B1
