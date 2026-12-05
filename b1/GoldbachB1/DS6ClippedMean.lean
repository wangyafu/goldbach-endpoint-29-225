import GoldbachB1.DS6ClippedScore
import GoldbachB1.GuardedTensorMean
import Goldbach.DoubleSieve6ProfilesGuard

/-! The DS6 certificate keeps its mean margin after clipping its decomposed slots. -/

open Finset Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

/-- Each row has one clipped decomposed score and one whole score given by the
original table on the fine boxes. -/
def clippedSideScore (decomposed : Bool) (g : Grid) (D : Table) (original : RoughType → ℝ)
    (J : ℕ) (ε : ℝ) : RoughType → ℝ :=
  if decomposed then scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε)
  else boxedScore g J original

/-- A bound on the endpoints of the table comparison, uniform in the two
analytic cutoffs. It also bounds the original table by specialization. -/
def UniformClippedScoreBound (g : Grid) (D : Table) (B : ℝ) : Prop :=
  0 ≤ B ∧ |D.score g .prime| ≤ B ∧ ∀ typeLimit shortLimit k, k ≤ 7 → ∀ u : Fin k → ℝ,
    |scoreWithCutoffs g D typeLimit shortLimit (.composite k u)| ≤ B

/-- A shift retains all original score values on the unmarked cells of the
chosen grid. This agreement is used in the physical comparison. -/
def ClippedMeshAgreement (g : Grid) (J : ℕ) (ε : ℝ) : Prop :=
  ∀ k ≤ 7, ∀ (j : FineCell J k), ¬ cellMarked g j → ∀ u ∈ enlargedCell g j, ∀ D : Table,
    scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε) (.composite k u) =
      D.score g (.composite k u)

private theorem exists_clippedSide_bound {g : Grid} {F : RoughType → ℝ}
    (hF : ChamberScore g F) (D : Table) : ∃ B : ℝ, UniformClippedScoreBound g D B ∧
      |F .prime| ≤ B ∧ ∀ k ≤ 7, ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B := by
  obtain ⟨B, hB, hPrime, hCap⟩ := hF.bounded
  obtain ⟨C, _, hTablePrime, hTableCap⟩ := scoreWithCutoffs_uniform_bound g D
  refine ⟨max B C, ⟨hB.trans (le_max_left ..), hTablePrime.trans (le_max_right ..), ?_⟩,
    hPrime.trans (le_max_left ..), fun k hk u => (hCap k hk u).trans (le_max_left ..)⟩
  exact fun lo hi k hk u => (hTableCap lo hi k hk u).trans (le_max_right ..)

private theorem clippedSideScore_mean_bounds {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J : ℕ} (hJ : 0 < J)
    (D : Table) {F : RoughType → ℝ} (hF : ChamberScore g F) {ε B : ℝ} (d : Bool)
    (hTable : d = true → F = D.score g) (hUniform : UniformClippedScoreBound g D B)
    (hPrime : |F .prime| ≤ B) (hCap : ∀ k ≤ 7, ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B)
    (hAgree : ClippedMeshAgreement g J ε) :
    |typeMean t (clippedSideScore d g D F J ε)| ≤ B * typeMean t (fun _ => 1) ∧
    |typeMean t (clippedSideScore d g D F J ε) - typeMean t F| ≤
      2 * B * typeMean t (boundaryScore g J) := by
  cases d with
  | false =>
    have hBox (k : ℕ) (hk : k ≤ 7) (u : Fin k → ℝ) :
        |boxedScore g J F (.composite k u)| ≤ B := by
      simp only [boxedScore, cellScore]
      split_ifs
      · exact hCap k hk _
      · simpa using hUniform.1
    have hBoxMeasurable : TypeBoundedMeasurable (boxedScore g J F) :=
      ⟨B, hUniform.1, fun k hk => ⟨boxedScore_measurable g J k _, hBox k hk⟩⟩
    exact ⟨typeMean_abs_le_rough hg ht ht' hBoxMeasurable hUniform.1 hPrime hBox,
      boxedMean_error hg ht ht' hJ hF hUniform.1 hCap⟩
  | true =>
    rw [hTable rfl] at hCap ⊢
    let G := scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε)
    have hClipped (k : ℕ) (hk : k ≤ 7) (u : Fin k → ℝ) : |G (.composite k u)| ≤ B :=
      hUniform.2.2 _ _ k hk u
    have hG : TypeBoundedMeasurable G :=
      ⟨B, hUniform.1, fun k hk => ⟨measurable_scoreWithCutoffs g D _ _ k, hClipped k hk⟩⟩
    exact ⟨typeMean_abs_le_rough hg ht ht' hG hUniform.1 hUniform.2.1 hClipped,
      clippedScore_mean_error hg ht ht' hJ D hUniform.1 (fun k hk u => ⟨hClipped k hk u, hCap k hk u⟩)
        (fun k hk j hj u hu => hAgree k hk j hj u hu D)⟩

/-- Select one mesh and two inward cutoffs while preserving the exact margin
paid by the finite comparison certificate. The absolute bounds are uniform in
the two shifts, so the mesh may be chosen before the shifts. -/
theorem exists_ds6_clipped_guarded_mean {ι : Type*} [Fintype ι] {t : ℚ}
    {leftGrid rightGrid : Grid} (hgl : leftGrid.Valid t) (hgr : rightGrid.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7)
    (table : ι → Table) (leftOriginal rightOriginal : ι → RoughType → ℝ)
    (coefficient : ι → ℝ) (decomposeLeft : ι → Bool)
    (hLeftChamber : ∀ i, ChamberScore leftGrid (leftOriginal i))
    (hRightChamber : ∀ i, ChamberScore rightGrid (rightOriginal i))
    (hLeftTable : ∀ i, decomposeLeft i = true → leftOriginal i = (table i).score leftGrid)
    (hRightTable : ∀ i, (!(decomposeLeft i)) = true → rightOriginal i = (table i).score rightGrid)
    {μ allowance margin : ℝ} (hμ : 0 < μ) (hallowance : 0 < allowance)
    (hNet : margin ≤ (∑ i, coefficient i *
      (typeMean t (leftOriginal i) * typeMean t (rightOriginal i))) - allowance) :
    ∃ J : ℕ, 0 < J ∧ ∃ εL εR : ℝ, 0 < εL ∧ εL < μ ∧ 0 < εR ∧ εR < μ ∧
      (∃ M : ℕ, 0 < M ∧ εL = 1 / (M : ℝ)) ∧ (∃ M : ℕ, 0 < M ∧ εR = 1 / (M : ℝ)) ∧
      ∃ l r : ι → ℝ,
        (∀ i, UniformClippedScoreBound leftGrid (table i) (l i) ∧
          |leftOriginal i .prime| ≤ l i ∧ ∀ k ≤ 7, ∀ u : Fin k → ℝ, |leftOriginal i (.composite k u)| ≤ l i) ∧
        (∀ i, UniformClippedScoreBound rightGrid (table i) (r i) ∧
          |rightOriginal i .prime| ≤ r i ∧ ∀ k ≤ 7, ∀ u : Fin k → ℝ, |rightOriginal i (.composite k u)| ≤ r i) ∧
        ClippedMeshAgreement leftGrid J εL ∧ ClippedMeshAgreement rightGrid J εR ∧
        margin ≤ (∑ i, coefficient i *
          (typeMean t (clippedSideScore (decomposeLeft i) leftGrid (table i) (leftOriginal i) J εL) *
           typeMean t (clippedSideScore (!(decomposeLeft i)) rightGrid (table i) (rightOriginal i) J εR))) -
          boundaryConstant coefficient l r * boundaryMass
            (typeMean t (fun _ => 1)) (typeMean t (fun _ => 1))
            (typeMean t (boundaryScore leftGrid J)) (typeMean t (boundaryScore rightGrid J)) := by
  choose l hl using fun i => exists_clippedSide_bound (hLeftChamber i) (table i)
  choose r hr using fun i => exists_clippedSide_bound (hRightChamber i) (table i)
  let U := typeMean t (fun _ => 1)
  let A := tensorBudget coefficient l r
  let C := boundaryConstant coefficient l r
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (hl i).1.1 (hr i).1.1)
  have hC : 0 ≤ C := by dsimp only [C, boundaryConstant]; linarith only [hA]
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by linarith)
  have hU : 0 ≤ U := typeMean_nonneg t (fun _ => zero_le_one) htR
  obtain ⟨J, hJ₀, hPrice⟩ := exists_guarded_boundary_mesh
    (fun J ↦ typeMean t (boundaryScore leftGrid J)) (fun J ↦ typeMean t (boundaryScore rightGrid J))
    hU hU (show 0 ≤ 2 * A + C by positivity) hallowance
    (fun _ hJ ↦ boundaryMean_le hgl ht ht' hJ) (fun _ hJ ↦ boundaryMean_le hgr ht ht' hJ)
  obtain ⟨εL, hεL, hεLμ, hLrep, hAgreeL⟩ := exists_ds6_clipped_score_eq hgl J μ hμ
  obtain ⟨εR, hεR, hεRμ, hRrep, hAgreeR⟩ := exists_ds6_clipped_score_eq hgr J μ hμ
  refine ⟨J, hJ₀, εL, εR, hεL, hεLμ, hεR, hεRμ, hLrep, hRrep, l, r, hl, hr, hAgreeL, hAgreeR, ?_⟩
  have hL (i : ι) := clippedSideScore_mean_bounds hgl ht ht' hJ₀ (table i) (hLeftChamber i)
    (ε := εL) (decomposeLeft i) (hLeftTable i) (hl i).1 (hl i).2.1 (hl i).2.2 hAgreeL
  have hR (i : ι) := clippedSideScore_mean_bounds hgr ht ht' hJ₀ (table i) (hRightChamber i)
    (ε := εR) (!(decomposeLeft i)) (hRightTable i) (hr i).1 (hr i).2.1 (hr i).2.2 hAgreeR
  exact guardedTensorMean_lower coefficient l r _ _ _ _
    (fun i => typeMean_abs_le_rough hgl ht ht'
      (ChamberScore.typeBoundedMeasurable (g := leftGrid) (F := leftOriginal i) (hLeftChamber i))
      (hl i).1.1 (hl i).2.1 (hl i).2.2)
    (fun i => (hR i).1) (fun i => (hL i).2) (fun i => (hR i).2) hPrice.le hNet

#print axioms clippedSideScore_mean_bounds
#print axioms exists_ds6_clipped_guarded_mean

end

end GoldbachT12.B1
