import GoldbachT12.Comparison.RationalSimplexMass
import GoldbachT12.Comparison.ArchivedCubatureRules

/-! Midpoint spreads and the order-selection rule of the locked mass certificate. -/

open MeasureTheory Set
open scoped BigOperators Matrix

namespace GoldbachT12.T12

private def vertexLo {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) (i : Fin (n+1)) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v j i)

private def vertexHi {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) (i : Fin (n+1)) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j i)

def simplexCenter {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) (i : Fin (n+1)) : ℚ :=
  (vertexLo v i + vertexHi v i)/2

def simplexSpread {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) (i : Fin (n+1)) : ℚ :=
  (vertexHi v i - vertexLo v i)/(vertexHi v i + vertexLo v i)

def simplexMaxSpread {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (simplexSpread v)

private theorem simplexSpread_bounds {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ)
    (hv : ∀ j i, 0 < v j i) (i : Fin (n+1)) :
    0 < simplexCenter v i ∧ 0 ≤ simplexSpread v i ∧ simplexSpread v i < 1 ∧
      ∀ j, |1-v j i/simplexCenter v i| ≤ simplexSpread v i := by
  have hl (j : Fin (n+1)) : vertexLo v i ≤ v j i := Finset.inf'_le _ (Finset.mem_univ j)
  have hu (j : Fin (n+1)) : v j i ≤ vertexHi v i :=
    Finset.le_sup' (fun j ↦ v j i) (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ v j i)
  have hlo : 0 < vertexLo v i := by
    unfold vertexLo
    rw [hj]
    exact hv j i
  have hlu := (hl 0).trans (hu 0)
  have hsum : 0 < vertexHi v i + vertexLo v i := by linarith
  refine ⟨by unfold simplexCenter; linarith,
    div_nonneg (sub_nonneg.mpr hlu) hsum.le, (div_lt_one hsum).mpr (by linarith), fun j ↦ ?_⟩
  have h := midpoint_relative_bound (lo := (vertexLo v i : ℝ)) (hi := (vertexHi v i : ℝ))
    (x := (v j i : ℝ)) (by exact_mod_cast hlo) ⟨by exact_mod_cast hl j, by exact_mod_cast hu j⟩
  unfold simplexCenter simplexSpread
  exact_mod_cast h

def simplexTailRatio (n s : ℕ) (R : ℚ) : ℚ :=
  (((2*s+2+(n+1) : ℕ) : ℚ)/((2*s+2+1 : ℕ) : ℚ))*R

private def archiveOrderAccepts {n : ℕ} (ρ : Fin (n+1) → ℚ) (R : ℚ) (s : ℕ) : Bool :=
  let q := simplexTailRatio n s R
  decide (q < 1) && (s == 5 ||
    let nodes := grundmannMollerNodes n s
    let weight := ∑ i : Fin nodes.length, |nodes[i.val].weight|
    decide ((1+weight)*(completeHomogeneous ρ (2*s+2)/(1-q))*200000 < 1))

def archiveSimplexOrder {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) : Option ℕ :=
  ([1, 2, 3, 4, 5] : List ℕ).find? (archiveOrderAccepts (simplexSpread v) (simplexMaxSpread v))

def archiveSimplexBoundsAt {n : ℕ} (v : Fin (n+1) → Fin (n+1) → ℚ) (s : ℕ) : ℤ × ℤ :=
  rationalSimplexInterval v (grundmannMollerNodes n s) (simplexCenter v) (simplexSpread v)
    (2*s+2) (simplexMaxSpread v) (10^26)

theorem archiveSimplexBoundsAt_sound {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 7)
    (v : Fin (n+1) → Fin (n+1) → ℚ) (hpos : ∀ j i, 0 < v j i)
    (hdet : (simplexEdgeMatrix v).det ≠ 0) (hsum : ∀ j, ∑ i, v j i = 1)
    {s : ℕ} (horder : archiveSimplexOrder v = some s) :
    let vReal : Fin (n+1) → Fin (n+1) → ℝ := fun j i ↦ v j i
    let hdetReal : (simplexEdgeMatrix vReal).det ≠ 0 :=
      fun he ↦ hdet (Rat.cast_eq_zero.mp ((cast_simplexEdgeDet v).trans he))
    let mass := ∫ y in projectedSimplexMap vReal hdetReal '' coordinateSimplex n 1,
      ∏ i, (completeProjectedPoint y i)⁻¹
    let bounds := archiveSimplexBoundsAt v s
    (bounds.1 : ℝ)/(10^26) ≤ mass ∧ mass ≤ (bounds.2 : ℝ)/(10^26) := by
  have hdata (i : Fin (n+1)) := simplexSpread_bounds v hpos i
  have hle (i : Fin (n+1)) : simplexSpread v i ≤ simplexMaxSpread v :=
    Finset.le_sup' _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (simplexSpread v)
  have hR : simplexMaxSpread v < 1 := by
    unfold simplexMaxSpread
    rw [hj]
    exact (hdata j).2.2.1
  have ht := List.mem_of_find?_eq_some horder
  have hs : 1 ≤ s ∧ s ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  have ha := List.find?_some horder
  unfold archiveOrderAccepts at ha
  simp only [Bool.and_eq_true] at ha
  have hq : simplexTailRatio n s (simplexMaxSpread v) < 1 := of_decide_eq_true ha.1
  have hmom := archivedGrundmannMoller_moments hn hN hs.1 hs.2
  have he : 2*s+2-1 = 2*s+1 := by omega
  have h := rationalSimplexInterval_sound v hdet hsum (simplexCenter v) (simplexSpread v)
    (2*s+2) (fun i ↦ (hdata i).1) ((hdata 0).2.1.trans (hle 0)) hR (fun j i ↦ (hdata i).2.2.2 j)
    hle hq (by norm_num : (0 : ℚ) < 10^26) (grundmannMoller_nodes_inside n s)
    (by rw [he]; exact hmom)
  simpa only [archiveSimplexBoundsAt, Rat.cast_pow, Rat.cast_ofNat] using h

#print axioms archiveSimplexBoundsAt_sound

end GoldbachT12.T12
