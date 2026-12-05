import GoldbachB1.B1_Endpoint29_225
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command Filter GoldbachT12 GoldbachT12.Endpoint GoldbachT12.B1

example :
    ∃ b c C D : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      (∀ᶠ X : ℕ in atTop,
        ((fewSums X b).card : ℝ) ≤ (X : ℝ) ^ (29 / 225 : ℝ) * logScale X ^ C ∧
        ((classicalExceptions X).card : ℝ) ≤ D * (X : ℝ) ^ (29 / 225 : ℝ) * logScale X ^ C) ∧
      (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
        (A ⊆ fewSums X b → energyLower (29 / 225) (C + 11 * (k : ℝ)) X k A) ∧
        (A ⊆ sumQuarter X b 0 → energyLower (29 / 225) (C + 10 * (k : ℝ)) X k A)) :=
  endpoint_29_225

#print axioms endpoint_29_225

run_cmd do
  let endpoint := `GoldbachT12.B1.endpoint_29_225
  let env := (← getEnv).setExporting false
  let axioms ← withEnv env (collectAxioms endpoint)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axioms.filter (fun n ↦ !allowed.contains n)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in endpoint_29_225: {unexpected}"

  let forbidden := #[`GoldbachT12.SpectralInputs, `Goldbach.DS7, `Goldbach.Published.Spectral150,
    `GoldbachT12.L05, `GoldbachT12.L08, `GoldbachT12.L09]
  let mut seen : Std.HashSet Name := {}
  let mut pending := [endpoint]
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.any (·.isPrefixOf n) then
      throwError "Forbidden proof dependency {n}"
    let some info := env.find? n | throwError "Missing proof dependency {n}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
  let required : Array (Name × Name) := #[
    (`LFunction_eq_zero_re, `Main),
    (`New.grh, `New.Main),
    (`Goldbach.DS6.Finite.compact225_certificate, `Goldbach.DoubleSieve6Data225Certificate),
    (`Goldbach.DS6.Pieces.rampWeight_layers, `Goldbach.DoubleSieve6PiecesRamps),
    (`GoldbachT12.B1.upstream_drollModelInputs, `GoldbachB1.DrollModel),
    (`GoldbachT12.B1.compact225_clipping, `GoldbachB1.DS6WitnessClip),
    (`GoldbachT12.B1.compact225_clipped_fourierGap, `GoldbachB1.DS6CompactGap),
    (`GoldbachT12.B1.compact225_clipped_wholeCircle, `GoldbachB1.DS6WholeCircle),
    (`GoldbachT12.B1.eventually_wholeCircle_of_coefficient_bound, `GoldbachB1.StepVarianceTransfer),
    (`GoldbachT12.B1.compact225_clipped_stepVariance, `GoldbachB1.DS6WholeStep),
    (`GoldbachT12.B1.squareIntegral_stepWindow_of_expSum_variance, `GoldbachB1.StepVarianceTransfer),
    (`GoldbachT12.B1.eventually_compact_low_of_grid_bounds, `GoldbachB1.WholeLowTransfer),
    (`GoldbachT12.B1.mixedIntegral_Icc_average_le, `GoldbachB1.MixedLayerAverage),
    (`GoldbachT12.B1.eventually_compact225_row_mixed, `GoldbachB1.DS6SharpMixed),
    (`GoldbachT12.B1.eventually_ds6_pairedFree_spectrum, `GoldbachB1.DS6PairedSpectrum),
    (`GoldbachT12.B1.frozenMesh_coeff_sum_le, `GoldbachB1.SharpSpectrumAssembly),
    (`GoldbachT12.B1.finiteTransform_freezing_split, `GoldbachB1.SharpSpectrumAssembly),
    (`GoldbachT12.B1.eventually_frozenPrefixBox_geometry, `GoldbachB1.DS6FrozenBoxBounds),
    (`GoldbachT12.B1.frozenPrefixBoxIndices_card, `GoldbachB1.DS6FrozenBoxBounds),
    (`GoldbachT12.B1.frozenPrefixBox_atoms, `GoldbachB1.DS6FrozenBoxes),
    (`GoldbachT12.B1.ds6PrefixBox_sum, `GoldbachB1.DS6PrefixBox),
    (`GoldbachT12.B1.ds6_primeBox_prefixScale_spectrum, `GoldbachB1.DS6PrefixSpectrum),
    (`GoldbachT12.B1.ds6_box_prefix_probability_spectrum, `GoldbachB1.DS6Spectrum),
    (`GoldbachT12.B1.typeI_strictEndpoint_square, `GoldbachB1.TypeIEndpoint),
    (`GoldbachT12.Endpoint.typeI_squareIntegral_of_envelope, `GoldbachT12.Endpoint.TypeIClosure),
    (`GoldbachT12.Endpoint.l11_l20_prefixSet_to_narrowProbability, `GoldbachT12.Endpoint.PrefixPullback),
    (`GoldbachT12.L15.l15_scaledPrimeSchurClosure, `GoldbachT12.L15_PrimeSchurClosure),
    (`GoldbachT12.L16.l16_rectangle_budgets, `GoldbachT12.L16_PrimeStopping),
    (`GoldbachT12.Endpoint.l20_squareIntegralTransfer, `GoldbachT12.Endpoint.SpectrumTransfer),
    (`GoldbachT12.l20_scaledIntegralTransfer, `GoldbachT12.L20_ProbSpectrumCover),
    (`GoldbachT12.L22.l22_productTruncation, `GoldbachT12.L22_ProductTruncation),
    (`GoldbachT12.Endpoint.energy_of_comparison, `GoldbachT12.Endpoint.EnergyClosure),
    (`GoldbachT12.Endpoint.sum_energy_extend, `GoldbachT12.Endpoint.Covering),
    (`GoldbachT12.Endpoint.local_count_of_energy, `GoldbachT12.Endpoint.Covering),
    (`GoldbachT12.Endpoint.classicalExceptions_dyadic, `GoldbachT12.Endpoint.Covering)]
  for (declaration, source) in required do
    unless seen.contains declaration do throwError "Missing endpoint proof dependency {declaration}"
    let some index := env.getModuleIdxFor? declaration
      | throwError "Missing source module for {declaration}"
    let actual := env.allImportedModuleNames[index.toNat]!
    unless actual == source do
      throwError "Wrong source module for {declaration}: expected {source}, got {actual}"
  logInfo m!"Audited {endpoint} through {seen.size} declarations"
