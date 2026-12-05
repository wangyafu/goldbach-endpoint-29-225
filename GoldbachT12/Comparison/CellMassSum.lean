import GoldbachT12.Comparison.ProjectedSimplex

/-! Adding cell masses across a finite partition with null affine interfaces. -/

open MeasureTheory Set Function
open scoped BigOperators

namespace GoldbachT12.T12

theorem addHaar_linearLevelSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (l : E →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (d : ℝ) : μ {x | l x = d} = 0 := by
  let A := (affineSpan ℝ ({d} : Set ℝ)).comap l.toAffineMap
  have hA : (A : Set E) = {x | l x = d} := by
    ext x
    simp [A]
  rw [← hA]
  apply Measure.addHaar_affineSubspace
  intro htop
  have he (x : E) : l x = d := by
    change x ∈ ({x | l x = d} : Set E)
    rw [← hA, htop]
    trivial
  have hd : d = 0 := (he 0).symm.trans l.map_zero
  exact hl (LinearMap.ext fun x ↦ (he x).trans hd)

theorem integral_cells {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (t : Finset ι) {cells : ι → Set X}
    (hm : ∀ i ∈ t, MeasurableSet (cells i))
    (hi : ∀ i ∈ t, IntegrableOn f (cells i) μ)
    (hd : (↑t : Set ι).Pairwise (AEDisjoint μ on cells)) :
    ∫ x in ⋃ i ∈ t, cells i, f x ∂μ = ∑ i ∈ t, ∫ x in cells i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.forall_mem_insert] at hm hi
    have hdt : (↑t : Set ι).Pairwise (AEDisjoint μ on cells) := by
      intro i hi' j hj' hij
      exact hd (Finset.mem_insert_of_mem hi') (Finset.mem_insert_of_mem hj') hij
    have hsep : AEDisjoint μ (cells a) (⋃ i ∈ t, cells i) := by
      simp only [AEDisjoint, inter_iUnion]
      refine (measure_biUnion_null_iff t.finite_toSet.countable).2 fun i hmem ↦ ?_
      exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hmem)
        (ne_of_mem_of_not_mem hmem ha).symm
    rw [Finset.set_biUnion_insert, setIntegral_union₀ hsep
      (Finset.measurableSet_biUnion _ hm.2).nullMeasurableSet hi.1
      (integrableOn_finset_iUnion.2 hi.2), Finset.sum_insert ha, ih hm.2 hi.2 hdt]

theorem cellPartition_ae_cover {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (t : Finset ι) {cells : ι → Set X} {region : Set X}
    (hfin : μ region ≠ ⊤) (hm : ∀ i ∈ t, MeasurableSet (cells i))
    (hd : (↑t : Set ι).Pairwise (AEDisjoint μ on cells))
    (hsub : ∀ i ∈ t, cells i ⊆ region) (hvol : ∑ i ∈ t, μ (cells i) = μ region) :
    region =ᵐ[μ] ⋃ i ∈ t, cells i := by
  let total := ⋃ i ∈ t, cells i
  have ht : total ⊆ region := Set.iUnion₂_subset hsub
  have he : μ total = μ region :=
    (measure_biUnion_finset₀ hd (fun i hi ↦ (hm i hi).nullMeasurableSet)).trans hvol
  have hmeas : MeasurableSet total := Finset.measurableSet_biUnion t hm
  have hnull : μ (region \ total) = 0 := by
    rw [measure_sdiff ht hmeas.nullMeasurableSet (he.symm ▸ hfin), he, tsub_self]
  exact (ae_le_set.mpr hnull).antisymm (LE.le.eventuallyLE ht)

private theorem pairwise_aedisjoint_of_linearCuts {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (t : Finset ι) {cells : ι → Set E}
    (hcut : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ (l : E →ₗ[ℝ] ℝ) (d : ℝ), l ≠ 0 ∧
      cells i ∩ cells j ⊆ {x | l x = d}) :
    (↑t : Set ι).Pairwise (AEDisjoint μ on cells) := by
  intro i hi j hj hij
  obtain ⟨l, d, hl, hsubset⟩ := hcut i hi j hj hij
  exact measure_mono_null hsubset (addHaar_linearLevelSet μ l hl d)

theorem integral_cells_outward {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (t : Finset ι) {cells : ι → Set E} {f : E → ℝ}
    {region : Set E} (hcover : region =ᵐ[μ] ⋃ i ∈ t, cells i)
    (hm : ∀ i ∈ t, MeasurableSet (cells i)) (hi : ∀ i ∈ t, IntegrableOn f (cells i) μ)
    (hcut : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ (l : E →ₗ[ℝ] ℝ) (d : ℝ), l ≠ 0 ∧
      cells i ∩ cells j ⊆ {x | l x = d})
    {scale : ℝ} (lo up : ι → ℤ)
    (hb : ∀ i ∈ t, (lo i : ℝ)/scale ≤ (∫ x in cells i, f x ∂μ) ∧
      (∫ x in cells i, f x ∂μ) ≤ (up i : ℝ)/scale) :
    ((∑ i ∈ t, lo i : ℤ) : ℝ)/scale ≤ (∫ x in region, f x ∂μ) ∧
      (∫ x in region, f x ∂μ) ≤ ((∑ i ∈ t, up i : ℤ) : ℝ)/scale := by
  have hd := pairwise_aedisjoint_of_linearCuts μ t hcut
  rw [setIntegral_congr_set hcover, integral_cells t hm hi hd,
    Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i hmem ↦ (hb i hmem).1,
    Finset.sum_le_sum fun i hmem ↦ (hb i hmem).2⟩

theorem integral_cells_outward_of_volume {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (t : Finset ι) {cells : ι → Set E} {f : E → ℝ}
    {region : Set E} (hfin : μ region ≠ ⊤)
    (hsub : ∀ i ∈ t, cells i ⊆ region) (hvol : ∑ i ∈ t, μ (cells i) = μ region)
    (hm : ∀ i ∈ t, MeasurableSet (cells i)) (hi : ∀ i ∈ t, IntegrableOn f (cells i) μ)
    (hcut : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ (l : E →ₗ[ℝ] ℝ) (d : ℝ), l ≠ 0 ∧
      cells i ∩ cells j ⊆ {x | l x = d})
    {scale : ℝ} (lo up : ι → ℤ)
    (hb : ∀ i ∈ t, (lo i : ℝ)/scale ≤ (∫ x in cells i, f x ∂μ) ∧
      (∫ x in cells i, f x ∂μ) ≤ (up i : ℝ)/scale) :
    ((∑ i ∈ t, lo i : ℤ) : ℝ)/scale ≤ (∫ x in region, f x ∂μ) ∧
      (∫ x in region, f x ∂μ) ≤ ((∑ i ∈ t, up i : ℤ) : ℝ)/scale :=
  integral_cells_outward μ t
    (cellPartition_ae_cover t hfin hm (pairwise_aedisjoint_of_linearCuts μ t hcut) hsub hvol)
    hm hi hcut lo up hb

#print axioms addHaar_linearLevelSet
#print axioms integral_cells
#print axioms cellPartition_ae_cover
#print axioms integral_cells_outward
#print axioms integral_cells_outward_of_volume

end GoldbachT12.T12
