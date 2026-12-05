import GoldbachB1.CutoffSeparation
import Goldbach.DoubleSieve6ProfilesCells

/-! The two inward DS6 cutoffs change labels only in boxes charged by the
existing boundary guard. -/

open Finset Goldbach.DS6

namespace GoldbachT12.B1

private theorem isCompact_enlargedCell (g : Grid) {J k : ℕ} (j : FineCell J k) :
    IsCompact (enlargedCell g j) := by
  have hclosed : IsClosed (closedTypes g k) := by
    change IsClosed ({u : Fin k → ℝ | Monotone u} ∩
      ({u : Fin k → ℝ | ∑ i, u i = 1} ∩ {u : Fin k → ℝ | (fun _ ↦ (g.exponent : ℝ)) ≤ u}))
    exact isClosed_monotone.inter
      ((isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const).inter
        (isClosed_le continuous_const continuous_id))
  have hcell : enlargedCell g j = closedTypes g k ∩
      Set.Icc (fun i ↦ fineLo J (j i) - 2 / J) (fun i ↦ fineHi J (j i) + 2 / J) := by
    ext u
    exact and_congr_right fun _ ↦ forall_and
  rw [hcell]
  exact isCompact_Icc.inter_left hclosed

/-- All unmarked cells in the certificate degrees stay uniformly away from
each tested wall. The margin can be decreased before it is used. -/
theorem exists_ds6_mesh_cutoff_separation (g : Grid) (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ), k ≤ 7 → ∀ (j : FineCell J k), ¬ cellMarked g j →
      ∀ u ∈ enlargedCell g j, ∀ p : g.Wall k,
        ε ≤ |(g.denominator : ℝ) * (∑ i ∈ p.val.1, u i) - (p.val.2 : ℝ)| := by
  classical
  let ι := Σ k : Fin 8, {j : FineCell J k.val // ¬ cellMarked g j} × g.Wall k.val
  let box (i : ι) : Set (Fin i.1.val → ℝ) := enlargedCell g i.2.1.val
  let wall (i : ι) (u : Fin i.1.val → ℝ) : ℝ :=
    (g.denominator : ℝ) * (∑ j ∈ i.2.2.val.1, u j) - (i.2.2.val.2 : ℝ)
  have hc (i : ι) : Continuous (wall i) := by
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_apply j)).sub continuous_const
  obtain ⟨ε, hε, hsep⟩ := exists_uniform_wall_separation box wall
    (fun i ↦ isCompact_enlargedCell g i.2.1.val) hc (fun i u hu hz ↦
      i.2.1.property ⟨u, hu, i.2.2, sub_eq_zero.mp hz⟩)
  refine ⟨ε, hε, fun k hk j hj u hu p ↦ ?_⟩
  exact hsep ⟨⟨k, by omega⟩, ⟨j, hj⟩, p⟩ u hu

/-- On an unmarked box the same inward shift works for all proper Type I
groups and all short-prime coordinates. The shift is in grid coordinates. -/
theorem exists_ds6_cutoff_clip {g : Grid} {t : ℚ} (hg : g.Valid t) (J : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < μ ∧ (∃ M : ℕ, 0 < M ∧ ε = 1 / (M : ℝ)) ∧
      ∀ (k : ℕ), k ≤ 7 → ∀ (j : FineCell J k), ¬ cellMarked g j →
      ∀ u ∈ enlargedCell g j,
        (∀ s ∈ Goldbach.DS5Plan.properGroups,
          ((g.denominator : ℝ) * (∑ i ∈ s, u i) < (g.typeILimit : ℝ) - ε) ↔
            (g.denominator : ℝ) * (∑ i ∈ s, u i) < (g.typeILimit : ℝ)) ∧
        (∀ i, ((g.denominator : ℝ) * u i < (g.shortLimit : ℝ) - ε) ↔
            (g.denominator : ℝ) * u i < (g.shortLimit : ℝ)) := by
  classical
  obtain ⟨r, hr, hsep⟩ := exists_ds6_mesh_cutoff_separation g J
  obtain ⟨M, hM, hε, hεmin⟩ := exists_inverse_nat_below (lt_min hr hμ)
  let ε := (1 : ℝ) / M
  have hεr : ε < r := hεmin.trans_le (min_le_left r μ)
  have hεμ : ε < μ := hεmin.trans_le (min_le_right r μ)
  refine ⟨ε, hε, hεμ, ⟨M, hM, rfl⟩, fun k hk j hj u hu ↦ ?_⟩
  have hlt (p : g.Wall k) :
      ((g.denominator : ℝ) * (∑ i ∈ p.val.1, u i) < (p.val.2 : ℝ) - ε) ↔
        (g.denominator : ℝ) * (∑ i ∈ p.val.1, u i) < (p.val.2 : ℝ) := by
    constructor
    · intro h
      linarith only [h, hε]
    · intro h
      have hs := hsep k hk j hj u hu p
      rw [abs_of_neg (sub_neg.mpr h)] at hs
      linarith only [hs, hεr]
  refine ⟨fun s hs ↦ ?_, fun i ↦ ?_⟩
  · have hw : (s, g.typeILimit) ∈ g.wallTests k :=
      mem_union_left _ (mem_product.mpr ⟨hs, List.mem_toFinset.mpr hg.typeI_wall⟩)
    exact hlt ⟨(s, g.typeILimit), hw⟩
  · have hw : ({i}, g.shortLimit) ∈ g.wallTests k :=
      mem_union_right _ (mem_image.mpr ⟨(i, g.shortLimit),
        mem_product.mpr ⟨mem_univ _, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩, rfl⟩)
    simpa only [sum_singleton] using hlt ⟨({i}, g.shortLimit), hw⟩

#print axioms exists_ds6_mesh_cutoff_separation
#print axioms exists_ds6_cutoff_clip

end GoldbachT12.B1
