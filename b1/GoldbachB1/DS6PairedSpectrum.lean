import GoldbachB1.DS6FrozenBoxBounds
import GoldbachB1.FreeSpectrumLogSaving
import GoldbachB1.SharpSpectrumAssembly
import GoldbachB1.MixedLayerAverage

/-! The L22 paired free term on the narrow probability spectrum. -/

open Filter Finset MeasureTheory Goldbach Goldbach.DS5Plan Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem pairedFreeWeightAt_cut_circle (g : Grid) (D : DS6.Table) (out : ℝ × ℝ) (hlo : 1 < out.1)
    {X : ℕ} (hX : 0 < X) (Z : ℕ) (z H : ℝ) (α : Torus) :
    finiteTransform X (pairedFreeWeightAt g D out X Z z H out.1) α =
      ∑ i ∈ frozenPrefixBoxIndices g X z H,
        frozenPairedCoefficient D i.2.1 X i.1.1 i.1.2 z H *
          circleBoxSum (prefixScale X (i.1.1 * i.1.2)) (frozenPrefixBox g X Z out i) ((i.1.1 * i.1.2) • α) := by
  let y : ℝ := AddCircle.equivIco (1 : ℝ) 0 α
  rw [← show (y : Torus) = α from AddCircle.coe_equivIco, pairedFreeWeightAt_cut_boxSum g D out hlo hX]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, circleBoxSum_coe_real]

theorem eventually_ds6_pairedFree_spectrum (GRH : DirichletLZerosOnLine)
    (g : Grid) (hg : 0 < g.denominator) (D : DS6.Table) (hD : D.Valid)
    {a t' t σ r s θ ρ ρ' C ξ B : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 400) (ha : 2000 * r ≤ a) (ha' : a < 1 / 6)
    (hσ : 2000 * r ≤ σ) (hρ' : 2 * r ≤ ρ') (hs : 0 ≤ s) (hsr : 2 * s < r / 4)
    (hat : a + 2 * s < t') (htt : t' + 2 * θ < t) (hθ : θ ≤ 1 / 2)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 2) (hheight : θ + ρ' < ρ) (hC : 1 ≤ C)
    (hξ : 0 < ξ) (hv : 0 ≤ 1 / 8 + a / 4 - σ)
    (hshort : knotExponent g g.shortLimit < (1 - θ) * (1 / 8 + a / 4 - σ))
    (hgap : 2 * (θ + ξ) < ((3 * r / 4 - s) / 2) * (1 - θ)) :
    ∀ᶠ X : ℕ in atTop, ∀ (out : ℝ × ℝ), x X / 4 ≤ out.1 → out.1 ≤ out.2 → out.2 ≤ 2 * x X →
      ∀ (z : ℝ) (Z : ℕ) (chart : NarrowFareyChart X) (p : ProbabilityWeight) {η : ℝ},
        p.HasSpanAtMost ((X : ℝ) * logScale X ^ C) → p.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 →
        0 < η → η ≤ 1 → η⁻¹ ≤ (X : ℝ) ^ ((1 - θ) * s) * logScale X ^ C →
        squareIntegral (S' p η ρ chart.toFareyChart)
          (finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z (x X ^ (θ / 2)) n n)) ≤
          x X * logScale X ^ (-B) := by
  let e := ((3 * r / 4 - s) / 2) * (1 - θ)
  let δ := e - 2 * (θ + ξ)
  let A := 48 * coefficientBudget D * (rectangleKeys g).card
  have hBudget : 0 ≤ coefficientBudget D := (coefficientBudget_pos D).le
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hθ' : θ < 1 := by linarith
  obtain ⟨F, hF, hspectrum⟩ := ds6_primeBox_prefixScale_spectrum GRH hr hr' ha ha' hσ hρ' hs hsr
    hat htt hθ hρ hρ₁ hheight hC
  obtain ⟨δ', E, hδ', hE, herror⟩ := eventually_pairedFreeWeightAt_freezing_square g hg D hD hξ
  obtain ⟨N, _, hwidth⟩ := eventually_scaled_rpow_le 16 (u := 1 - ξ) (v := 1) (by linarith)
  let ε := min δ δ'
  let K := 2 * (A ^ 2 * F + E)
  have hε : 0 < ε := lt_min hδ hδ'
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  filter_upwards [hspectrum, herror, eventually_frozenPrefixBox_geometry g hg hθ' hv hshort,
    eventually_prefixScale_atTop hθ' 3, eventually_ge_atTop N, eventually_ge_atTop (16 : ℕ),
    eventually_powerBound_log_saving (B := B) hK hε 8] with X hspec herr hgeometry hsize hN hX hlog
  intro out hlo hle hhi z Z chart p η hp hpm hη hη₁ hη'
  let I (Y : ℕ) : ℝ × ℝ := if Y = X then out else (x Y / 4, x Y)
  have hI (Y : ℕ) (_ : 3 ≤ Y) : x Y / 8 ≤ (I Y).1 ∧ (I Y).1 ≤ (I Y).2 ∧ (I Y).2 ≤ 2 * x Y := by
    have hy : 0 ≤ x Y := Nat.cast_nonneg _
    by_cases he : Y = X
    · subst Y
      simp only [I, if_pos rfl]
      exact ⟨by linarith only [hy, hlo], hle, hhi⟩
    · simp only [I, if_neg he]
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨M⟩ := choose_output_mesh I hξ hI
  have hIX : I X = out := if_pos rfl
  have hX₀ : 0 < X := by omega
  have hX₃ : 3 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr hX₀
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr hX₀
  have hL₁ : 1 ≤ logScale X := logScale_one_le hX₀
  have hw : x X ^ (1 - ξ) ≤ x X / 16 := by
    have h : 16 * x X ^ (1 - ξ) ≤ x X ^ (1 : ℝ) := hwidth X hN
    rw [Real.rpow_one] at h
    linarith only [h]
  have hlo' (j : Fin (M.count X)) : x X / 4 ≤ (M.ends X j).1 := by
    exact hlo.trans (by simpa only [hIX] using (M.bounds X hX₃ j).1)
  have hhi' (j : Fin (M.count X)) : (M.ends X j).2 ≤ 2 * x X := by
    exact (show (M.ends X j).2 ≤ out.2 by simpa only [hIX] using (M.bounds X hX₃ j).2.1).trans hhi
  have hcut (j : Fin (M.count X)) : 1 < (M.ends X j).1 := by
    have h : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    linarith only [hlo' j, h]
  let H := x X ^ (θ / 2)
  let U := S' p η ρ chart.toFareyChart
  let m (i : FrozenPrefixBoxIndex) := i.1.1 * i.1.2
  let S := frozenPrefixBoxIndices g X z H
  let J := (univ : Finset (Fin (M.count X))).sigma fun _ ↦ S
  let c (j : Σ _ : Fin (M.count X), FrozenPrefixBoxIndex) :=
    frozenPairedCoefficient D j.2.2.1 X j.2.1.1 j.2.1.2 z H
  let f (j : Σ _ : Fin (M.count X), FrozenPrefixBoxIndex) (α : Torus) :=
    circleBoxSum (prefixScale X (m j.2)) (frozenPrefixBox g X Z (M.ends X j.1) j.2) (m j.2 • α)
  let frozen := finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z H (M.reference X n) n)
  let error := finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z H n n -
    pairedFreeWeightAt g D out X Z z H (M.reference X n) n)
  have hprefix (p' : ℕ × ℕ) (hp' : p' ∈ prefixIndices z H X ×ˢ prefixIndices z H X) :
      0 < p'.1 * p'.2 ∧ ((p'.1 * p'.2 : ℕ) : ℝ) ≤ x X ^ θ := by
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp'
    refine ⟨Nat.mul_pos (mem_Icc.mp (mem_filter.mp hp₁).1).1 (mem_Icc.mp (mem_filter.mp hp₂).1).1, ?_⟩
    have h := pairedPrefix_product_le (r := θ / 2) hX₀ (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
    simpa only [x, show 2 * (θ / 2) = θ by ring] using h
  have hY (p' : ℕ × ℕ) (hp' : p' ∈ prefixIndices z H X ×ˢ prefixIndices z H X) :
      3 ≤ prefixScale X (p'.1 * p'.2) := hsize _ (hprefix p' hp').1 (hprefix p' hp').2
  have hform : frozen = fun α ↦ ∑ j ∈ J, c j * f j α := by
    funext α
    have hf (n : ℕ) : pairedFreeWeightAt g D out X Z z H (M.reference X n) n =
        ∑ j : Fin (M.count X), pairedFreeWeightAt g D (M.ends X j) X Z z H (M.ends X j).1 n := by
      simpa only [hIX] using pairedFreeWeightAt_mesh M g D hX₃ Z n z H
    simp_rw [frozen, hf]
    have heq := finiteTransform_sum_mul (univ : Finset (Fin (M.count X))) X (fun _ ↦ 1)
      (fun j n ↦ pairedFreeWeightAt g D (M.ends X j) X Z z H (M.ends X j).1 n) α
    simp only [one_mul] at heq
    rw [heq]
    simp only [J, sum_sigma]
    exact sum_congr rfl fun j _ ↦ pairedFreeWeightAt_cut_circle g D _ (hcut j) hX₀ Z z H α
  have hcoeff : (∑ j ∈ J, ‖c j‖) ≤ A * logScale X ^ 4 * x X ^ (θ + ξ) := by
    have ht (j : Fin (M.count X)) : (∑ i ∈ S, ‖c ⟨j,i⟩‖) ≤
        (16 * coefficientBudget D * (rectangleKeys g).card) * logScale X ^ 4 * H ^ 2 :=
      frozenPrefixBox_coefficient_sum g D hD hX₃ (by positivity) hY
    have hcount : (Fintype.card (Fin (M.count X)) : ℝ) ≤ 3 * x X ^ ξ := by
      simpa only [Fintype.card_fin] using M.size X hX₃
    calc
      _ ≤ 3 * (16 * coefficientBudget D * (rectangleKeys g).card) * logScale X ^ 4 * x X ^ (θ + ξ) :=
        frozenMesh_coeff_sum_le S c hx (by positivity) hcount ht
      _ = _ := by dsimp only [A]; ring
  have hfun (j : Σ _ : Fin (M.count X), FrozenPrefixBoxIndex) : MemLp (f j) 2 haar := by
    exact ((continuous_circleBoxSum _ _).comp (continuous_nsmul (m j.2))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbox (j : Σ _ : Fin (M.count X), FrozenPrefixBoxIndex) (hj : j ∈ J) :
      squareIntegral U (f j) ≤ F * x X ^ (1 - e) := by
    have hi : j.2 ∈ S := (mem_sigma.mp hj).2
    obtain hgeom | hz := hgeometry z Z (M.ends X j.1) (hlo' j.1) j.2 hi
    · obtain ⟨hm, hmr⟩ := hprefix j.2.1 (mem_sigma.mp hi).1
      exact hspec _ hm hmr chart _ p hp hpm hη hη₁ hη' hgeom.1 hgeom.2.1 hgeom.2.2
    · have hzero : f j = 0 := funext fun α ↦ hz (m j.2 • α)
      rw [hzero]
      simp [squareIntegral, show 0 ≤ F * x X ^ (1 - e) by positivity]
  have href (n : ℕ) (_ : n ∈ Ioc 0 X) (hn : outputTest out n) :
      ∃ hi : ℝ, x X / 16 ≤ M.reference X n ∧ hi ≤ 4 * x X ∧ (n : ℝ) ∈ Set.Ioc (M.reference X n) hi ∧
        hi - M.reference X n ≤ x X ^ (1 - ξ) ∧ 1 < M.reference X n ∧ (n : ℝ) < 2 * M.reference X n := by
    have hn' : (n : ℝ) ∈ Set.Ioc (I X).1 (I X).2 := by rw [hIX]; exact hn.2
    obtain ⟨j, hj, _⟩ := (M.cover X hX₃ n).mp hn'
    rw [M.reference_eq hX₃ j hn' hj]
    refine ⟨(M.ends X j).2, ?_, ?_, hj, (M.bounds X hX₃ j).2.2, hcut j, ?_⟩
    · linarith only [hlo' j, hx]
    · linarith only [hhi' j, hx]
    · linarith only [hj.2, hlo' j, hw, (M.bounds X hX₃ j).2.2, hx]
  have herrorU : squareIntegral U error ≤ E * x X ^ (1 - δ') :=
    (squareIntegral_mono (Endpoint.finiteTransform_memLp _ _) (Set.subset_univ _)).trans
      (herr out (M.reference X) href Z z H)
  have hsplit : finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z H n n) = fun α ↦ frozen α + error α :=
    finiteTransform_freezing_split X (fun n ↦ pairedFreeWeightAt g D out X Z z H n n)
      (fun n ↦ pairedFreeWeightAt g D out X Z z H (M.reference X n) n)
  change squareIntegral U (finiteTransform X (fun n ↦ pairedFreeWeightAt g D out X Z z H n n)) ≤
    x X * logScale X ^ (-B)
  rw [hsplit]
  exact (squareIntegral_frozen_sum_add_le J U c f frozen error (A := A) (u := θ + ξ) (e := e) (δ := δ')
    hx₁ hL₁ hF.le hE.le hform
    (Endpoint.finiteTransform_memLp _ _) (Endpoint.finiteTransform_memLp _ _) (fun j _ ↦ hfun j)
    hcoeff hbox herrorU).trans hlog

#print axioms pairedFreeWeightAt_cut_circle
#print axioms eventually_ds6_pairedFree_spectrum

end

end GoldbachT12.B1
