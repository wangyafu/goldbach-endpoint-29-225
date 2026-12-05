import GoldbachB1.DS6FrozenFourier
import GoldbachB1.DS6PrefixBox
import GoldbachB1.PrefixDyadicSum
import Goldbach.DoubleSieve6PiecesFrozenBox
import Batteries.Tactic.OpenPrivate

/-! Convert the exact frozen rectangle expansion to two-smooth boxes at the
scale of the remaining factors. -/

open Finset Goldbach Goldbach.DS5Plan Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16
open private primeCut sideCut primeCut_spec sideCut_spec from Goldbach.DoubleSieve6PiecesFrozenBox

noncomputable section

abbrev FrozenPrefixBoxIndex := Σ _ : ℕ × ℕ, (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def frozenPrefixBoxIndices (g : Grid) (X : ℕ) (z H : ℝ) : Finset FrozenPrefixBoxIndex :=
  (prefixIndices z H X ×ˢ prefixIndices z H X).sigma fun p ↦
    let S := srSides (prefixScale X (p.1 * p.2))
    rectangleKeys g ×ˢ (S ×ˢ S ×ˢ S)

def frozenPrefixBox (g : Grid) (X Z : ℕ) (out : ℝ × ℝ) (i : FrozenPrefixBoxIndex) : TwoSmoothBox :=
  ds6PrefixBox X i.1.1 i.1.2 (i.2.2.1, i.2.2.2.1, i.2.2.2.2)
    (primeCut g Z X i.2.1.1 out.1) (sideCut g X i.2.1.2.1 out.1) (sideCut g X i.2.1.2.2 out.1) out

theorem frozenPairedTerm_factors {g : Grid} {key : ℕ × ℕ × ℕ} {X Z a b q u v : ℕ} {out : ℝ × ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : frozenPairedTerm g key X Z a b q u v out) :
    q ∈ Icc 1 (prefixScale X (a * b)) ∧ u ∈ Icc 1 (prefixScale X (a * b)) ∧ v ∈ Icc 1 (prefixScale X (a * b)) := by
  have hq : 0 < q := h.1.pos
  have hu : 0 < u := Nat.pos_of_ne_zero fun he ↦ by simpa [he, sideTest] using h.2.2.2.1
  have hv : 0 < v := Nat.pos_of_ne_zero fun he ↦ by simpa [he, sideTest] using h.2.2.2.2.1
  have hcap := h.2.2.2.2.2.2
  have hX : 0 < X := (Nat.mul_pos (Nat.mul_pos hq (Nat.mul_pos ha hu)) (Nat.mul_pos hb hv)).trans_le hcap
  have he : (a * b) * (q * u * v) = q * (a * u) * (b * v) := by ac_rfl
  have hp : q * u * v ≤ prefixScale X (a * b) :=
    Nat.le_of_mul_le_mul_left ((he.trans_le hcap).trans (prefixScale_cover hX (Nat.mul_pos ha hb))) (Nat.mul_pos ha hb)
  exact ⟨mem_Icc.mpr ⟨hq, ((Nat.le_mul_of_pos_right _ hu).trans (Nat.le_mul_of_pos_right _ hv)).trans hp⟩,
    mem_Icc.mpr ⟨hu, ((Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_right _ hv)).trans hp⟩,
    mem_Icc.mpr ⟨hv, (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hu)).trans hp⟩⟩

private theorem prefixDyad_eq (Y' D : ℕ) :
    dyad Y' D = (Icc 1 (Y Y')).filter (· ∈ J_N D) := by
  ext n
  simp only [dyad, J_N, mem_filter, mem_Ico]
  norm_cast

theorem frozenPrefixBox_atoms {X Z : ℕ} (hX : 0 < X) (g : Grid) (out : ℝ × ℝ) (hlo : 1 < out.1)
    (i : FrozenPrefixBoxIndex) (ha : 0 < i.1.1) (hb : 0 < i.1.2) (α : ℝ) :
    let a := i.1.1
    let b := i.1.2
    let Y' := prefixScale X (a * b)
    boxSum Y' (frozenPrefixBox g X Z out i) (((a * b : ℕ) : ℝ) * α) =
      ∑ q ∈ dyad Y' i.2.2.1, ∑ u ∈ dyad Y' i.2.2.2.1, ∑ v ∈ dyad Y' i.2.2.2.2,
        if frozenPairedTerm g i.2.1 X Z a b q u v out then Goldbach.e ((q * (a * u) * (b * v) : ℕ) * α) else 0 := by
  dsimp only [frozenPrefixBox]
  rw [ds6PrefixBox_sum ha hb hX]
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  let a := i.1.1
  let b := i.1.2
  let n := q * (a * u) * (b * v)
  by_cases hcap : n ≤ X
  · have hq₀ := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hv₀ := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hU := Nat.mul_pos ha hu₀
    have hV := Nat.mul_pos hb hv₀
    have hqX := ((Nat.le_mul_of_pos_right _ hU).trans (Nat.le_mul_of_pos_right _ hV)).trans hcap
    have hUX := ((Nat.le_mul_of_pos_left _ hq₀).trans (Nat.le_mul_of_pos_right _ hV)).trans hcap
    have hVX := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hU)).trans hcap
    have hp := primeCut_spec g Z X i.2.1.1 hlo (mem_Icc.mpr ⟨hq₀, hqX⟩)
    have hl := sideCut_spec g X i.2.1.2.1 hlo (mem_Icc.mpr ⟨hU, hUX⟩)
    have hr := sideCut_spec g X i.2.1.2.2 hlo (mem_Icc.mpr ⟨hV, hVX⟩)
    simp only [frozenPairedTerm, hp, hl, hr, and_assoc] <;>
      (split <;> rename_i h <;> simp only [h, true_and, if_true, if_false])
  · have hno : ¬frozenPairedTerm g i.2.1 X Z a b q u v out := fun h ↦ hcap h.2.2.2.2.2.2
    simp [n, a, b, hcap, hno]

theorem pairedFreeWeightAt_cut_boxSum (g : Grid) (D : DS6.Table) (out : ℝ × ℝ) (hlo : 1 < out.1)
    {X : ℕ} (hX : 0 < X) (Z : ℕ) (z H α : ℝ) :
    finiteTransform X (pairedFreeWeightAt g D out X Z z H out.1) (α : Torus) =
      ∑ i ∈ frozenPrefixBoxIndices g X z H,
        frozenPairedCoefficient D i.2.1 X i.1.1 i.1.2 z H *
          boxSum (prefixScale X (i.1.1 * i.1.2)) (frozenPrefixBox g X Z out i) (((i.1.1 * i.1.2 : ℕ) : ℝ) * α) := by
  rw [pairedFreeWeightAt_cut_fourier g D out hlo, frozenPrefixBoxIndices, sum_sigma]
  simp only [sum_product]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ sum_congr rfl fun k _ ↦ ?_
  have ha₀ := (mem_Icc.mp (mem_filter.mp ha).1).1
  have hb₀ := (mem_Icc.mp (mem_filter.mp hb).1).1
  let Y' := prefixScale X (a * b)
  let A := frozenPairedCoefficient D k X a b z H
  let F (q u v : ℕ) := if frozenPairedTerm g k X Z a b q u v out then
    A * Goldbach.e ((q * (a * u) * (b * v) : ℕ) * α) else 0
  have hs q u v (hnz : F q u v ≠ 0) :
      q ∈ Icc 1 Y' ∧ u ∈ Icc 1 Y' ∧ v ∈ Icc 1 Y' :=
    frozenPairedTerm_factors ha₀ hb₀ (by by_contra h; exact hnz (if_neg h))
  have hYX : Y' ≤ X := by unfold Y' prefixScale; have := Nat.div_le_self (X - 1) (a * b); omega
  have hYY : Y' ≤ Y Y' := by unfold Y; omega
  calc
    _ = ∑ q ∈ Icc 1 Y', ∑ u ∈ Icc 1 Y', ∑ v ∈ Icc 1 Y', F q u v :=
      sum_threeFactors_of_support (Icc_subset_Icc_right hYX) F hs
    _ = ∑ q ∈ Icc 1 (Y Y'), ∑ u ∈ Icc 1 (Y Y'), ∑ v ∈ Icc 1 (Y Y'), F q u v :=
      (sum_threeFactors_of_support (Icc_subset_Icc_right hYY) F hs).symm
    _ = _ := by
      rw [sum_threeFactors_dyadic]
      refine sum_congr rfl fun Q _ ↦ sum_congr rfl fun U _ ↦ sum_congr rfl fun V _ ↦ ?_
      let i : FrozenPrefixBoxIndex := ⟨(a,b), k, (Q,U,V)⟩
      rw [frozenPrefixBox_atoms hX g out hlo i ha₀ hb₀]
      simp only [prefixDyad_eq, mul_sum]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      by_cases ht : frozenPairedTerm g k X Z a b q u v out <;> simp [F, A, i, ht]

#print axioms frozenPairedTerm_factors
#print axioms frozenPrefixBox_atoms
#print axioms pairedFreeWeightAt_cut_boxSum

end

end GoldbachT12.B1
