import GoldbachB1.AggregateBranchMixed
import GoldbachB1.DS6CenteredSlices
import GoldbachB1.DS6CompactLayers
import GoldbachB1.DS6SharpSpectrum
import GoldbachB1.EndpointParameters29

/-! Close the L15 mixed integral for each actual guarded DS6 row at `29/225`,
using the exact weighted average of sharp cuts. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16 L22

theorem eventually_compact225_row_mixed (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : RangeParams)
    (i : Goldbach.DS6.Finite.compact225.GuardedIndex) :
    let w := Goldbach.DS6.Finite.compact225
    let b := W.branches (w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos) i
    ∃ C B c : ℝ, 2 ≤ C ∧ 0 < B ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, growthWindow X c k → ∀ A : Finset ℤ, ∀ hA : A.Nonempty,
        (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2 * X) →
        (tupleProbability hA k).squareMass ≤ (X : ℝ) ^ (-(29 / 225 : ℝ)) *
          logScale X ^ (-(rowThresholdExponent C + 1 + 10 * (k : ℝ))) →
        mixedIntegral (S (tupleProbability hA k) ((logScale X ^ (-5 : ℝ)) ^ k))
          (signedCenteredTransform b p.primeSide X) (decomposedTransform b X) ≤ B * X / logScale X := by
  let w := Goldbach.DS6.Finite.compact225
  let ψ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
  let b := W.branches ψ i
  let t : ℝ := 29 / 225
  let ρ : ℝ := 1 / 120
  let e : ℝ := 1 / 1000
  have hWexp : (w.exponent : ℝ) = t := by
    change ((29 / 225 : ℚ) : ℝ) = t
    norm_num [t]
  obtain ⟨M, hM, _, D, hD, hRamp⟩ := compact225_decomposed_eq_rampWeight W ψ i
  let g := compactClippedGrid M
  have hg : 0 < g.denominator := by change 0 < 3600 * M; omega
  change b.decomposed = rampWeight g D (w.exponent : ℝ) b.slot at hRamp
  rw [hWexp] at hRamp
  obtain ⟨hI, hShort⟩ := compactClippedGrid_endpoint_cutoffs hM
  have hcut : 0 < 1 / (3600 * (M : ℝ)) := by positivity
  have hI' : knotExponent g g.typeILimit < (1 + t) / 2 := by
    change ((compactClippedGrid M).typeILimit : ℝ) / (compactClippedGrid M).denominator < _
    rw [hI]
    exact sub_lt_self _ hcut
  have hShort' : knotExponent g g.shortLimit < 1 / 8 + t / 4 := by
    change ((compactClippedGrid M).shortLimit : ℝ) / (compactClippedGrid M).denominator < _
    rw [hShort]
    exact sub_lt_self _ hcut
  obtain ⟨ε, hε, hr, hr', ha, ha', hσ, hρ', hs, hsr, hat, htt, hθ, hθ₁, hh,
      hIu, hut, hu, hv, hvs, _, _, hgap⟩ := exists_endpoint29_parameters hI' hShort' (cap := 1) one_pos
  let r := ε / 4000
  let s := r / 16
  let θ := r / 100
  let q := s / 2
  let R := θ / 2
  have he : 0 < e := by norm_num [e]
  have hq : 0 < q := half_pos hs
  have hqs : q ≤ (1 - θ) * s := by
    calc
      q = (1 : ℝ) / 2 * s := by dsimp only [q]; ring
      _ ≤ (1 - θ) * s := mul_le_mul_of_nonneg_right (by dsimp only [θ, r]; linarith only [hθ₁]) hs.le
  have hqρ : 2 * e + q < ρ := by dsimp only [q, s, r, e, ρ]; linarith only [hr']
  have hqt : 2 * e + q < t := by dsimp only [q, s, r, e, t]; linarith only [hr']
  have hqAdd : q < 2 * e + q := by linarith only [he]
  let J := sharpColumnIndices g
  let G := 2 * coefficientBudget D
  have hG : 0 ≤ G := by dsimp only [G]; linarith [coefficientBudget_pos D]
  obtain ⟨C₀, K₀, hC₀, hK₀, hSlice⟩ := eventually_compact225_centeredSlice H W p p.nu_eq i g D hD he
  let C := max C₀ (32769 : ℝ)
  let K := max K₀ (∑ j ∈ J, 9 * (sharpColumnRough j : ℝ))
  have hC : 2 ≤ C := hC₀.trans (le_max_left ..)
  have hK : 1 ≤ K := hK₀.trans (le_max_left ..)
  have hlong (j : SharpColumnIndex) (hj : j ∈ J) :
      (2 ^ (2 * sharpColumnDegree j) - 1 : ℕ) + 3 ≤ 2 * C := by
    have hd := (sharpColumn_shape g hj).1
    have hpow : 2 ^ (2 * sharpColumnDegree j) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    have hk : (2 ^ (2 * sharpColumnDegree j) - 1 : ℕ) + 3 ≤ 65538 := by norm_num at hpow; omega
    refine (show ((2 ^ (2 * sharpColumnDegree j) - 1 : ℕ) : ℝ) + 3 ≤ 65538 by exact_mod_cast hk).trans ?_
    have hC' : (32769 : ℝ) ≤ C := le_max_right ..
    linarith
  have hFree := eventually_ds6_sharp_freeSpectrum H g hg D hD (C := C) (B := C + 6) (q := q) (ρ := ρ) (t := t)
    hr hr' ha ha' hσ hρ' hs.le hsr hat htt hθ₁ (by norm_num [t]) (by norm_num [ρ]) (by norm_num [ρ]) hh
    (by linarith) hθ hv hvs hgap hIu hu hut hqs (hqAdd.trans hqρ)
  let admissible (X : ℕ) (I : ℝ × ℝ) := x X / 4 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 2 * x X
  let F (X : ℕ) := signedCenteredTransform b p.primeSide X
  let V (X : ℕ) (I : ℝ × ℝ) := finiteTransform X (fun n ↦ (sharpWeight g D t (fun _ ↦ I) X n : ℂ))
  have hslices := hSlice.mono fun X h (chart : NarrowFareyChart X) (I : ℝ × ℝ) (_ : admissible X I) ↦
    h C K (le_max_left ..) (le_max_left ..) chart I
  have hscales := (eventually_ge_atTop (1 : ℕ)).mono fun X hX I (_ : admissible X I) j (_ : j ∈ J) ↦
    sharpColumnBranch_scale_le g D hD hX I j
  have hdecomp : ∀ᶠ X : ℕ in atTop, ∀ I : ℝ × ℝ, admissible X I → ∀ α,
      V X I α = ∑ j ∈ J, finiteTransform X ((sharpColumnBranch g D X I j).originalWeight (roughCutoff X t)) α := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX I hI α
    have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
    have hl : 0 < I.1 := (div_pos hx (by norm_num : (0 : ℝ) < 4)).trans_le hI.1
    simpa only [sr2Z_Y_eq_roughCutoff] using
      sharpWeight_transform_columns g hg D (by norm_num : (1 / 8 : ℝ) < 29 / 225) hX I hl (hl.trans_le hI.2.1) α
  have hfree := hFree.mono fun X h I (hI : admissible X I) ↦ h I hI.1 hI.2.1 hI.2.2
  obtain ⟨B, c, hB, hc, hMixed⟩ := eventually_mixedIntegral_of_roughBranches J admissible F V
    (sharpColumnBranch g D) (dmax := 8) (bmax := 2) (by decide) (fun _ hj ↦ sharpColumn_shape g hj)
    (C := C) (K := K) (ρ := ρ) (t := t) (δ := 1 / 200) (e := e) (G := G) (r := R) (q := q)
    hC hK hG (le_max_right ..) hlong (by norm_num [t]) (by norm_num) (half_pos hθ) hq
    (hqAdd.trans hqt) hqρ hqt hslices hscales hdecomp hfree
  refine ⟨C, B, c, hC, hB, hc, ?_⟩
  filter_upwards [hMixed, eventually_ge_atTop (1 : ℕ)] with X hMixed hX
  intro k hk A hA hI hmass
  let P := tupleProbability hA k
  let η := (logScale X ^ (-5 : ℝ)) ^ k
  have hX₀ : 0 < X := hX
  change mixedIntegral (S P η) (F X) (decomposedTransform b X) ≤ B * X / logScale X
  unfold decomposedTransform
  rw [hRamp]
  have hBudget : 0 ≤ B * (X : ℝ) / logScale X :=
    div_nonneg (mul_nonneg hB.le (Nat.cast_nonneg X)) (zero_le_one.trans (logScale_one_le hX))
  refine mixedIntegral_rampWeight_le g D t b.slot hX₀ _ _ (finiteTransform_memLp ..) hBudget ?_
  intro j hj
  exact hMixed k hk A hA hI hmass _ (rampSlice_quarter_support b.slot hj)

#print axioms eventually_compact225_row_mixed

end GoldbachT12.B1
