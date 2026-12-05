import GoldbachB1.DS6Cutoffs
import GoldbachB1.DS6ClippedGrid
import GoldbachB1.DS6ClippedTable
import Goldbach.DoubleSieve6MeanBoundary
import Goldbach.DoubleSieve6PiecesColumns

/-! DS6 table scores with inward analytic cutoffs and unchanged coefficient labels. -/

open Finset Goldbach.DS6 MeasureTheory
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

private def typeICharge (g : Grid) (D : Table) {k : ℕ}
    (cell : Fin k → ℕ) (aggregateCell : Finset (Fin k) → ℕ)
    (belongs : Finset (Fin k) → Prop) (s : Finset (Fin k)) : ℤ :=
  if belongs s then
    let cells := (s.toList.map cell).insertionSort (· ≤ ·)
    let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
      else some (aggregateCell s)
    D.coeff (.typeI cells aggregate)
  else 0

private def scoreFromLabels (g : Grid) (D : Table) {k : ℕ} (cell : Fin k → ℕ)
    (aggregateCell : Finset (Fin k) → ℕ)
    (loCell hiCell : Fin k → Finset (Fin k) → ℕ)
    (belongs : Finset (Fin k) → Prop) (isShort : Fin k → Prop) : ℝ :=
  let old := ∑ s ∈ Goldbach.DS5Plan.properGroups, typeICharge g D cell aggregateCell belongs s
  let marked := univ.filter isShort
  let sides := fun i =>
    let rest := univ.erase i
    rest.powerset.filter fun s => s.Nonempty ∧ s ≠ rest
  let full := ∑ i ∈ marked, (sides i).card * D.coeff (.full (cell i))
  let splits := ∑ i ∈ marked, ∑ s ∈ sides i,
    (D.coeff (.split (cell i) (loCell i s) none) +
      D.coeff (.split (cell i) (loCell i s) (some (hiCell i s))))
  (((D.coeff .constant + old + full : ℤ) : ℝ) + (splits : ℝ) / 2) / D.scale

def scoreWithCutoffs (g : Grid) (D : Table) (typeLimit shortLimit : ℝ) :
    RoughType → ℝ
  | .prime => (D.coeff .constant : ℝ) / D.scale
  | .composite k u =>
    let weight := fun s : Finset (Fin k) => ∑ i ∈ s, u i
    let other := fun (i : Fin k) s => weight (univ.erase i \ s)
    scoreFromLabels g D (fun i => g.primeCell (u i)) (fun s => g.bin g.aggregateKnots (weight s))
      (fun i s => g.bin g.sideKnots (min (weight s) (other i s)))
      (fun i s => g.bin g.sideKnots (max (weight s) (other i s)))
      (fun s => (g.denominator : ℝ) * weight s < typeLimit)
      (fun i => (g.denominator : ℝ) * u i < shortLimit)

theorem scoreWithCutoffs_original (g : Grid) (D : Table) (u : RoughType) :
    scoreWithCutoffs g D g.typeILimit g.shortLimit u = D.score g u := by
  cases u <;> rfl

/-- Realize the clipped score by an actual DS6 table and integer grid. This
identity supplies the table used by the sharp decomposition. -/
theorem compactClippedTable_score {M : ℕ} (hM : 0 < M) (D : Table) (v : RoughType) :
    (clippedTable D).score (compactClippedGrid M) v =
      scoreWithCutoffs Goldbach.DS6.Finite.compactGrid D
        (2032 - 1 / (M : ℝ)) (566 - 1 / (M : ℝ)) v := by
  rw [← scoreWithCutoffs_original (compactClippedGrid M) (clippedTable D)]
  cases v with
  | prime =>
    have hScale : (clippedTable D).scale = D.scale := rfl
    simp only [scoreWithCutoffs, clippedTable_coeff, coarsenClippedKey, hScale]
  | composite k u =>
    let g := compactClippedGrid M
    let g₀ := Goldbach.DS6.Finite.compactGrid
    let weight (s : Finset (Fin k)) := ∑ i ∈ s, u i
    let cell (i : Fin k) := g.primeCell (u i)
    let cell₀ (i : Fin k) := g₀.primeCell (u i)
    let agg (s : Finset (Fin k)) := g.bin g.aggregateKnots (weight s)
    let agg₀ (s : Finset (Fin k)) := g₀.bin g₀.aggregateKnots (weight s)
    let typeI (s : Finset (Fin k)) := (g.denominator : ℝ) * weight s < (g.typeILimit : ℝ)
    let typeI₀ (s : Finset (Fin k)) := (g₀.denominator : ℝ) * weight s < 2032 - 1 / (M : ℝ)
    let short (i : Fin k) := (g.denominator : ℝ) * u i < (g.shortLimit : ℝ)
    let short₀ (i : Fin k) := (g₀.denominator : ℝ) * u i < 566 - 1 / (M : ℝ)
    have hCell (i : Fin k) : cell i - 1 = cell₀ i := compactClippedGrid_primeCell hM (u i)
    have hagg (s : Finset (Fin k)) : agg s = agg₀ s := compactClippedGrid_aggregateBin hM _
    have hTypeI (s : Finset (Fin k)) : typeI s ↔ typeI₀ s := compactClippedGrid_typeI hM _
    have hShort (i : Fin k) : short i ↔ short₀ i := compactClippedGrid_short hM _
    have hMarked : univ.filter short = univ.filter short₀ := by
      ext i
      simp only [mem_filter, hShort]
    have hAggNonempty : g.aggregateKnots ≠ [] := by simp [g, compactClippedGrid]
    have hAggNonempty₀ : g₀.aggregateKnots ≠ [] := by simp [g₀, Goldbach.DS6.Finite.compactGrid]
    have hCharge (s : Finset (Fin k)) :
        typeICharge g (clippedTable D) cell agg typeI s = typeICharge g₀ D cell₀ agg₀ typeI₀ s := by
      have hCells : ((s.toList.map cell).insertionSort (· ≤ ·)).map (· - 1) =
          (s.toList.map cell₀).insertionSort (· ≤ ·) := by
        rw [sub_one_insertionSort, List.map_map]
        simp only [Function.comp_def, hCell]
      simp only [typeICharge, hTypeI s, hAggNonempty, hAggNonempty₀, or_false, hagg, clippedTable_coeff,
        coarsenClippedKey, hCells]
    let lo (i : Fin k) (s : Finset (Fin k)) :=
      g.bin g.sideKnots (min (weight s) (weight (univ.erase i \ s)))
    let hi (i : Fin k) (s : Finset (Fin k)) :=
      g.bin g.sideKnots (max (weight s) (weight (univ.erase i \ s)))
    let lo₀ (i : Fin k) (s : Finset (Fin k)) :=
      g₀.bin g₀.sideKnots (min (weight s) (weight (univ.erase i \ s)))
    let hi₀ (i : Fin k) (s : Finset (Fin k)) :=
      g₀.bin g₀.sideKnots (max (weight s) (weight (univ.erase i \ s)))
    have hLo (i : Fin k) (s : Finset (Fin k)) : lo i s = lo₀ i s := compactClippedGrid_sideBin hM _
    have hHi (i : Fin k) (s : Finset (Fin k)) : hi i s = hi₀ i s := compactClippedGrid_sideBin hM _
    change scoreFromLabels g (clippedTable D) cell agg lo hi typeI short =
      scoreFromLabels g₀ D cell₀ agg₀ lo₀ hi₀ typeI₀ short₀
    have hScale : (clippedTable D).scale = D.scale := rfl
    simp only [scoreFromLabels, hCharge, hMarked, hLo, hHi, hScale, clippedTable_coeff, coarsenClippedKey,
      hCell]

private theorem measurable_bin (g : Grid) (knots : List ℕ) : Measurable (g.bin knots) := by
  induction knots with
  | nil => exact measurable_const
  | cons b knots ih =>
    have hSet : MeasurableSet {v : ℝ | (b : ℝ) ≤ (g.denominator : ℝ) * v} :=
      measurableSet_le measurable_const (measurable_const.mul measurable_id)
    have he : g.bin (b :: knots) = fun v =>
        if (b : ℝ) ≤ (g.denominator : ℝ) * v then g.bin knots v + 1 else g.bin knots v := by
      funext v
      by_cases hv : (b : ℝ) ≤ (g.denominator : ℝ) * v <;>
        simp [Grid.bin, List.filter_cons, hv]
    rw [he]
    exact Measurable.ite hSet (ih.add measurable_const) ih

private def binIndex (g : Grid) (knots : List ℕ) (v : ℝ) : Fin (knots.length + 1) :=
  ⟨g.bin knots v, Nat.lt_succ_of_le (Goldbach.DS6.Pieces.bin_le_length g knots v)⟩

private theorem measurable_binIndex (g : Grid) (knots : List ℕ) : Measurable (binIndex g knots) := by
  have he : binIndex g knots = (Fin.ofNat (knots.length + 1)) ∘ g.bin knots := by
    funext v
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (binIndex g knots v).isLt).symm
  rw [he]
  exact (measurable_of_countable _).comp (measurable_bin g knots)

private abbrev ScoreLabels (g : Grid) (k : ℕ) :=
  (Fin k → Fin (g.primeKnots.length + 1)) ×
  (Finset (Fin k) → Fin (g.aggregateKnots.length + 1)) ×
  (Fin k → Finset (Fin k) → Fin (g.sideKnots.length + 1)) ×
  (Fin k → Finset (Fin k) → Fin (g.sideKnots.length + 1)) ×
  (Finset (Fin k) → Bool) × (Fin k → Bool)

private def scoreLabels (g : Grid) (typeLimit shortLimit : ℝ) {k : ℕ}
    (u : Fin k → ℝ) : ScoreLabels g k :=
  let weight := fun s : Finset (Fin k) => ∑ i ∈ s, u i
  let other := fun (i : Fin k) s => weight (univ.erase i \ s)
  ⟨fun i => binIndex g g.primeKnots (u i), fun s => binIndex g g.aggregateKnots (weight s),
    fun i s => binIndex g g.sideKnots (min (weight s) (other i s)),
    fun i s => binIndex g g.sideKnots (max (weight s) (other i s)),
    fun s => decide ((g.denominator : ℝ) * weight s < typeLimit),
    fun i => decide ((g.denominator : ℝ) * u i < shortLimit)⟩

private theorem measurable_scoreLabels (g : Grid) (typeLimit shortLimit : ℝ) (k : ℕ) :
    Measurable (scoreLabels g typeLimit shortLimit (k := k)) := by
  have hWeight (s : Finset (Fin k)) : Measurable (fun u : Fin k → ℝ => ∑ i ∈ s, u i) :=
    Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  have hDecide {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) (b : ℝ) :
      Measurable (fun u => decide (f u < b)) := by
    have he : (fun u => decide (f u < b)) = (fun u => if f u < b then true else false) := by
      funext u
      split_ifs <;> simp_all
    rw [he]
    exact Measurable.ite (measurableSet_lt hf measurable_const) measurable_const measurable_const
  apply Measurable.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_binIndex g g.primeKnots).comp (measurable_pi_apply i))
  apply Measurable.prodMk (measurable_pi_iff.mpr fun s =>
    (measurable_binIndex g g.aggregateKnots).comp (hWeight s))
  apply Measurable.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun s =>
    (measurable_binIndex g g.sideKnots).comp ((hWeight s).min (hWeight (univ.erase i \ s))))
  apply Measurable.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun s =>
    (measurable_binIndex g g.sideKnots).comp ((hWeight s).max (hWeight (univ.erase i \ s))))
  exact Measurable.prodMk
    (measurable_pi_iff.mpr fun s => hDecide (measurable_const.mul (hWeight s)) typeLimit)
    (measurable_pi_iff.mpr fun i => hDecide (measurable_const.mul (measurable_pi_apply i)) shortLimit)

private def scoreOfLabels (g : Grid) (D : Table) {k : ℕ} (l : ScoreLabels g k) : ℝ :=
  scoreFromLabels g D (fun i => (l.1 i).val - 1) (fun s => (l.2.1 s).val)
    (fun i s => (l.2.2.1 i s).val) (fun i s => (l.2.2.2.1 i s).val)
    (fun s => l.2.2.2.2.1 s = true) (fun i => l.2.2.2.2.2 i = true)

private theorem scoreOfLabels_eval (g : Grid) (D : Table) (typeLimit shortLimit : ℝ)
    {k : ℕ} (u : Fin k → ℝ) :
    scoreOfLabels g D (scoreLabels g typeLimit shortLimit u) =
      scoreWithCutoffs g D typeLimit shortLimit (.composite k u) := by
  simp only [scoreOfLabels, scoreLabels, binIndex, Grid.primeCell, decide_eq_true_eq, scoreWithCutoffs]

theorem measurable_scoreWithCutoffs (g : Grid) (D : Table) (typeLimit shortLimit : ℝ) (k : ℕ) :
    Measurable (fun u : Fin k → ℝ => scoreWithCutoffs g D typeLimit shortLimit (.composite k u)) := by
  simp_rw [← scoreOfLabels_eval]
  exact (measurable_of_countable (scoreOfLabels g D)).comp (measurable_scoreLabels g typeLimit shortLimit k)

/-- One bound works for every pair of analytic cutoffs. The labels take values
in the same finite type as the cutoffs vary. -/
theorem scoreWithCutoffs_uniform_bound (g : Grid) (D : Table) :
    ∃ B : ℝ, 0 ≤ B ∧ |D.score g .prime| ≤ B ∧
      ∀ typeLimit shortLimit k, k ≤ 7 → ∀ u : Fin k → ℝ,
        |scoreWithCutoffs g D typeLimit shortLimit (.composite k u)| ≤ B := by
  have hFinite (k : ℕ) : ∃ C : ℝ, ∀ l : ScoreLabels g k, |scoreOfLabels g D l| ≤ C := by
    let F := fun l : ScoreLabels g k => |scoreOfLabels g D l|
    obtain ⟨C, hC⟩ := (Set.finite_range F).bddAbove
    exact ⟨C, fun l ↦ hC (Set.mem_range_self l)⟩
  choose C hC using hFinite
  let B := |D.score g .prime| + ∑ k ∈ range 8, |C k|
  have hsum : 0 ≤ ∑ k ∈ range 8, |C k| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, add_nonneg (abs_nonneg _) hsum, le_add_of_nonneg_right hsum, ?_⟩
  intro typeLimit shortLimit k hk u
  calc
    _ = |scoreOfLabels g D (scoreLabels g typeLimit shortLimit u)| := by rw [scoreOfLabels_eval]
    _ ≤ C k := hC _ _
    _ ≤ |C k| := le_abs_self _
    _ ≤ ∑ j ∈ range 8, |C j| := single_le_sum (fun j _ => abs_nonneg (C j)) (mem_range.mpr (by omega))
    _ ≤ B := le_add_of_nonneg_left (abs_nonneg _)

/-- The clipped and original tables agree on each unmarked enlarged cell,
uniformly over all coefficient tables. The prime atom is unchanged as well. -/
theorem exists_ds6_clipped_score_eq {g : Grid} {t : ℚ} (hg : g.Valid t)
    (J : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < μ ∧ (∃ M : ℕ, 0 < M ∧ ε = 1 / (M : ℝ)) ∧
      ∀ (k : ℕ), k ≤ 7 → ∀ (j : FineCell J k), ¬ cellMarked g j →
        ∀ u ∈ enlargedCell g j, ∀ D : Table,
          scoreWithCutoffs g D (g.typeILimit - ε) (g.shortLimit - ε) (.composite k u) =
            D.score g (.composite k u) := by
  obtain ⟨ε, hε, hεμ, hεrep, hclip⟩ := exists_ds6_cutoff_clip hg J μ hμ
  refine ⟨ε, hε, hεμ, hεrep, fun k hk j hj u hu D ↦ ?_⟩
  obtain ⟨htype, hshort⟩ := hclip k hk j hj u hu
  let cell := fun i => g.primeCell (u i)
  let weight := fun s : Finset (Fin k) => ∑ i ∈ s, u i
  let aggregateCell := fun s => g.bin g.aggregateKnots (weight s)
  have hold :
      (∑ s ∈ Goldbach.DS5Plan.properGroups, typeICharge g D cell aggregateCell
        (fun s => (g.denominator : ℝ) * weight s < (g.typeILimit : ℝ) - ε) s) =
        ∑ s ∈ Goldbach.DS5Plan.properGroups, typeICharge g D cell aggregateCell
          (fun s => (g.denominator : ℝ) * weight s < (g.typeILimit : ℝ)) s := by
    apply sum_congr rfl
    intro s hs
    simp only [typeICharge, weight, htype s hs]
  have hmarked :
      (univ.filter fun i : Fin k => (g.denominator : ℝ) * u i < (g.shortLimit : ℝ) - ε) =
        univ.filter fun i : Fin k => (g.denominator : ℝ) * u i < (g.shortLimit : ℝ) := by
    ext i
    simp only [mem_filter, hshort i]
  rw [← scoreWithCutoffs_original g D (.composite k u)]
  dsimp only [cell, aggregateCell, weight] at hold
  simp only [scoreWithCutoffs, scoreFromLabels, hold, hmarked]

/-- The same marked-cell budget pays for the clipped decomposed score on the
sorted chart. The prime atom contributes no error. -/
theorem clippedScore_mean_error {g : Grid} {t : ℚ} (hg : g.Valid t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J : ℕ} (hJ : 0 < J)
    (D : Table) {typeLimit shortLimit B : ℝ} (hB : 0 ≤ B)
    (hCap : ∀ k ≤ 7, ∀ u : Fin k → ℝ,
      |scoreWithCutoffs g D typeLimit shortLimit (.composite k u)| ≤ B ∧
        |D.score g (.composite k u)| ≤ B)
    (hAgree : ∀ k ≤ 7, ∀ (j : FineCell J k), ¬ cellMarked g j → ∀ u ∈ enlargedCell g j,
      scoreWithCutoffs g D typeLimit shortLimit (.composite k u) = D.score g (.composite k u)) :
    |typeMean t (scoreWithCutoffs g D typeLimit shortLimit) - typeMean t (D.score g)| ≤
      2 * B * typeMean t (boundaryScore g J) := by
  let F := scoreWithCutoffs g D typeLimit shortLimit
  have hF : TypeBoundedMeasurable F :=
    ⟨B, hB, fun k hk => ⟨measurable_scoreWithCutoffs g D typeLimit shortLimit k,
      fun u => (hCap k hk u).1⟩⟩
  have hG : TypeBoundedMeasurable (D.score g) :=
    ChamberScore.typeBoundedMeasurable (table_chamberScore hg D)
  have hPaid : TypeBoundedMeasurable (fun u => 2 * B * boundaryScore g J u) := by
    refine ⟨2 * B, by positivity, fun k _ => ⟨measurable_const.mul (boundaryScore_measurable g J k), ?_⟩⟩
    intro u
    simp only [boundaryScore, mul_ite, mul_zero, mul_one, abs_ite, abs_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * B)]
    split_ifs <;> linarith
  have htR : 0 ≤ (g.exponent : ℝ) := by
    rw [hg.exponent_eq]
    exact_mod_cast (show 0 ≤ t by linarith)
  have h := typeMean_abs_sub_le hg ht ht' hF hG hPaid (by simp [F, scoreWithCutoffs, Table.score, boundaryScore])
    (fun k hk v hv => by
      let u := Goldbach.DS5Plan.closeSlice v
      let j := fineCellOf J u
      have hk₇ : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
      have hClosed : u ∈ closedTypes g (k + 1) := by
        refine ⟨hv.1, Goldbach.DS5Profile.closeAt_sum 1 v, ?_⟩
        rw [hg.exponent_eq]
        exact hv.2
      have hNonneg (i : Fin (k + 1)) : 0 ≤ u i := htR.trans (hClosed.2.2 i)
      have hCell : u ∈ enlargedCell g j := mem_enlargedCell_of_close hJ hClosed
        (fun i => ⟨hNonneg i, (single_le_sum (fun j _ => hNonneg j) (mem_univ i)).trans_eq hClosed.2.1⟩)
        (fun i => by simp [show 0 ≤ (2 : ℝ) / J by positivity])
      change |F (.composite (k + 1) u) - D.score g (.composite (k + 1) u)| ≤
        2 * B * (if cellMarked g j then 1 else 0)
      by_cases hm : cellMarked g j
      · rw [if_pos hm, mul_one]
        exact (abs_sub _ _).trans (by linarith only [(hCap _ hk₇ u).1, (hCap _ hk₇ u).2])
      · rw [show F (.composite (k + 1) u) = D.score g (.composite (k + 1) u) from
          hAgree _ hk₇ j hm u hCell, if_neg hm, sub_self, abs_zero, mul_zero])
  rwa [typeMean_smul] at h

#print axioms scoreWithCutoffs_original
#print axioms compactClippedTable_score
#print axioms measurable_scoreWithCutoffs
#print axioms scoreWithCutoffs_uniform_bound
#print axioms exists_ds6_clipped_score_eq
#print axioms clippedScore_mean_error

end

end GoldbachT12.B1
