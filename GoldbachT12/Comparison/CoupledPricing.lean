import GoldbachT12.Comparison.TerminalCharge

/-! A finite monotone coupling prices terminal layers without enumerating the layer grid. -/

open scoped BigOperators

namespace GoldbachT12.T12

noncomputable section

variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem layerMass_mono_codes (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) {r t : α → ℕ}
    (hle : ∀ x, r x ≤ t x) (s : ℕ) : layerMass w r s ≤ layerMass w t s := by
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hw x)
  unfold layerIndicator
  by_cases h : s < r x
  · simp [h,h.trans_le (hle x)]
  · by_cases ht : s < t x <;> simp [h,ht]

def fiberMass (w : α → ℝ) (r : α → ℕ) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ r x = k), w x

private theorem layerMass_fibers (w : α → ℝ) (r : α → ℕ) (s : ℕ) (I : Finset ℕ)
    (hI : ∀ x, r x ∈ I) : layerMass w r s = ∑ k ∈ I, if s < k then fiberMass w r k else 0 := by
  unfold layerMass
  rw [← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ hI x) (fun x ↦ w x*layerIndicator r s x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hs : s < k
  · simp only [fiberMass, if_pos hs]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [layerIndicator,(Finset.mem_filter.mp hx).2,hs]
  · rw [if_neg hs, ← Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [layerIndicator,(Finset.mem_filter.mp hx).2,hs]

theorem layerMass_le_of_fiberMass_le (w : α → ℝ) (m : ι → ℝ) (r : α → ℕ) (v : ι → ℕ)
    (h : ∀ k, fiberMass w r k ≤ fiberMass m v k) (s : ℕ) : layerMass w r s ≤ layerMass m v s := by
  let I := (Finset.univ.image r) ∪ (Finset.univ.image v)
  rw [layerMass_fibers w r s I (fun x ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ x))),
    layerMass_fibers m v s I (fun x ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ x)))]
  exact Finset.sum_le_sum fun k _ ↦ by split <;> simp [h k]

theorem comonotone_layer_min (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (u v : ι → ℕ)
    (hord : ∀ i j, u i < u j → v i ≤ v j) (s t : ℕ) :
    min (layerMass m u s) (layerMass m v t) =
      ∑ i, m i*(layerIndicator u s i*layerIndicator v t i) := by
  classical
  let U := Finset.univ.filter (fun i ↦ s < u i)
  let V := Finset.univ.filter (fun i ↦ t < v i)
  have hU : layerMass m u s = ∑ i ∈ U, m i := by simp [layerMass,layerIndicator,U,Finset.sum_filter]
  have hV : layerMass m v t = ∑ i ∈ V, m i := by simp [layerMass,layerIndicator,V,Finset.sum_filter]
  have hUV : (∑ i, m i*(layerIndicator u s i*layerIndicator v t i)) = ∑ i ∈ U ∩ V, m i := by
    have hf : U ∩ V = Finset.univ.filter (fun i ↦ s < u i ∧ t < v i) := by
      ext i; simp [U,V]
    rw [hf,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hu : s < u i <;> by_cases hv : t < v i <;> simp [layerIndicator,hu,hv]
  rw [hU,hV,hUV]
  by_cases hsub : U ⊆ V
  · rw [Finset.inter_eq_left.mpr hsub, min_eq_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hm i))]
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hsub
    have hsub' : V ⊆ U := by
      intro j hj
      by_contra hj'
      simp only [U,V,Finset.mem_filter,Finset.mem_univ,true_and] at hi hi' hj hj'
      exact not_lt_of_ge ((hord j i ((Nat.le_of_not_gt hj').trans_lt hi)).trans (Nat.le_of_not_gt hi')) hj
    rw [Finset.inter_eq_right.mpr hsub', min_eq_right (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun i _ _ ↦ hm i))]

theorem terminalCharge_mean_le_coupling (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (r l : α → ℕ)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (u v : ι → ℕ)
    (hord : ∀ i j, u i < u j → v i ≤ v j) {T : ℝ} (hT : totalMass w ≤ T) (H J : ℕ) (Q : ℝ)
    (hH : ∀ i, u i ≤ H) (hJ : ∀ i, v i ≤ J)
    (ha : ∀ s < H, layerMass w r s ≤ layerMass m u s)
    (hb : ∀ t < J, layerMass w l t ≤ layerMass m v t) :
    pairMean w (terminalCharge r l (layerMass m u) (layerMass m v) H J Q) ≤
      (Q^2)⁻¹*(T*∑ i, m i*((u i:ℝ)*(v i:ℝ))) := by
  refine (terminalCharge_mean_le w hw r l (layerMass m u) (layerMass m v) hT H J Q ha hb).trans_eq ?_
  congr 2
  simp_rw [comonotone_layer_min m hm u v hord]
  let F (i : ι) (s t : ℕ) := m i*(layerIndicator u s i*layerIndicator v t i)
  change (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range J, ∑ i, F i s t) = _
  calc
    _ = ∑ s ∈ Finset.range H, ∑ i, ∑ t ∈ Finset.range J, F i s t :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ s ∈ Finset.range H, ∑ t ∈ Finset.range J, F i s t := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [F, ← Finset.mul_sum, ← Finset.sum_mul, layer_sum u i (hH i), layer_sum v i (hJ i)]

#print axioms layerMass_mono_codes
#print axioms layerMass_le_of_fiberMass_le
#print axioms comonotone_layer_min
#print axioms terminalCharge_mean_le_coupling

end
end GoldbachT12.T12
