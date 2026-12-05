import GoldbachT12.Comparison.OrderedCellCertificate

/-! Combining rational simplex intervals into certified mass for the whole ordered slice. -/

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace GoldbachT12.T12

def orderedSliceVolumeQ (m : ℕ) (cut : ℚ) : ℚ :=
  (1-((m+2:ℕ):ℚ)*cut)^(m+1) / (((m+1).factorial : ℚ) * (m+2).factorial)

theorem orderedTruncatedSlice_mass_of_rational_cells {ι : Type*} {m : ℕ} (hn : m+1 ≤ 7)
    (cells : Finset ι) {cut : ℚ} (hcut : 0 < cut) (hcap : ((m+2:ℕ):ℚ)*cut ≤ 1)
    (v : ι → Fin (m+2) → Fin (m+2) → ℚ) (hd : ∀ i, (simplexEdgeMatrix (v i)).det ≠ 0)
    (hsum : ∀ i ∈ cells, ∀ j, ∑ k, v i j k = 1)
    (hlo : ∀ i ∈ cells, ∀ j, cut ≤ v i j 0) (hord : ∀ i ∈ cells, ∀ j, Monotone (v i j))
    (hvol : ∑ i ∈ cells, rationalProjectedVolume (v i) = orderedSliceVolumeQ m cut)
    (hsep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → ∃ (l : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ) (d : ℝ), l ≠ 0 ∧
      rationalSimplexRegion (v i) (hd i) ∩ rationalSimplexRegion (v j) (hd j) ⊆ {x | l x = d})
    (s : ι → ℕ) (hs : ∀ i ∈ cells, archiveSimplexOrder (v i) = some (s i)) :
    let lo := ∑ i ∈ cells, (archiveSimplexBoundsAt (v i) (s i)).1
    let up := ∑ i ∈ cells, (archiveSimplexBoundsAt (v i) (s i)).2
    let mass := ∫ y in orderedTruncatedSlice m cut, ∏ k, (completeProjectedPoint y k)⁻¹
    (lo : ℝ)/(10^26) ≤ mass ∧ mass ≤ (up : ℝ)/(10^26) := by
  let region := orderedTruncatedSlice m cut
  let piece (i : ι) := rationalSimplexRegion (v i) (hd i)
  have hc : IsCompact region := orderedTruncatedSlice_isCompact m cut
  have hp (i : ι) : IsCompact (piece i) := rationalSimplexRegion_isCompact _ _
  have hsub (i : ι) (hi : i ∈ cells) : piece i ⊆ region :=
    rationalSimplexRegion_subset_ordered (v i) (hd i) (hsum i hi) (hlo i hi) (hord i hi)
  have hcapReal : ((m+2:ℕ):ℝ)*(cut : ℝ) ≤ 1 := by
    have hr := (Rat.cast_le (K := ℝ)).2 hcap
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] using hr
  have hreal : ∑ i ∈ cells, volume.real (piece i) = volume.real region := by
    change ∑ i ∈ cells, volume.real (piece i) = volume.real (orderedTruncatedSlice m cut)
    rw [orderedTruncatedSlice_volume_real m cut hcapReal]
    simp_rw [piece, rationalSimplexRegion_volume_real]
    have he := congrArg (fun q : ℚ ↦ (q : ℝ)) hvol
    simpa only [orderedSliceVolumeQ, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_one, Rat.cast_natCast] using he
  have hm : ∑ i ∈ cells, volume (piece i) = volume region := by
    have hf : ∀ i ∈ cells, volume (piece i) ≠ ∞ := fun i _ ↦ (hp i).measure_lt_top.ne
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr hf) hc.measure_lt_top.ne).mp
    rw [ENNReal.toReal_sum hf]
    exact hreal
  have hint := orderedTruncatedSlice_density_integrable m (by exact_mod_cast hcut : 0 < (cut : ℝ))
  apply integral_cells_outward_of_volume volume cells hc.measure_lt_top.ne hsub hm
    (fun i _ ↦ (hp i).measurableSet) (fun i hi ↦ hint.mono_set (hsub i hi)) hsep
  intro i hi
  have hpos (j k : Fin (m+2)) : 0 < v i j k :=
    hcut.trans_le ((hlo i hi j).trans (hord i hi j (Fin.zero_le k)))
  exact archiveSimplexBoundsAt_sound (by omega) hn (v i) hpos (hd i) (hsum i hi) (hs i hi)

#print axioms orderedTruncatedSlice_mass_of_rational_cells

end GoldbachT12.T12
