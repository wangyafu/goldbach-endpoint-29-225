import GoldbachB1.SingleColumnExpansion
import Goldbach.DoubleSieve6PiecesIntervals
import Batteries.Tactic.OpenPrivate

/-! Reflect the actual DS6 Type I keys on the finite affine windows. -/

open Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16
open private markCells_eq_map from Goldbach.DoubleSieve6PiecesIntervals

noncomputable section

def singleMarkedSlots (k : ℕ) : Finset (Fin (k + 1)) := univ.erase 0

private def tagProductKnots {k : ℕ} (g : Grid) (S : Finset (Fin k)) (knots : List ℕ) :
    Finset (Finset (Fin k) × ℝ) := knots.toFinset.image fun b ↦ (S, knotExponent g b)

def singleRatioWalls (g : Grid) (k : ℕ) : Finset (Finset (Fin (k + 1)) × ℝ) :=
  ((univ : Finset (Fin k)).biUnion fun i ↦ tagProductKnots g {i.succ} g.primeKnots) ∪
    tagProductKnots g (singleMarkedSlots k) g.aggregateKnots

private def decodeProductBin {k : ℕ} (g : Grid) (S : Finset (Fin k)) (knots : List ℕ)
    (hits : Finset (Finset (Fin k) × ℝ)) : ℕ :=
  (knots.filter fun b ↦ decide ((S, knotExponent g b) ∉ hits)).length

private theorem decodeProductBin_eq {k : ℕ} (g : Grid) (hg : 0 < g.denominator) (S : Finset (Fin k))
    (n : ℕ) (v : Fin k → ℕ) (knots : List ℕ) (walls : Finset (Finset (Fin k) × ℝ))
    (hw : tagProductKnots g S knots ⊆ walls) :
    decodeProductBin g S knots (belowProductWalls walls n v) = g.bin knots (relative n (∏ j ∈ S, v j)) := by
  have hden : (0 : ℝ) < g.denominator := Nat.cast_pos.mpr hg
  rw [decodeProductBin, bin_eq_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  have hmem := hw (mem_image_of_mem (fun e ↦ (S, knotExponent g e)) (List.mem_toFinset.mpr hb))
  have he : (S, knotExponent g b) ∉ belowProductWalls walls n v ↔
      (b : ℝ) ≤ g.denominator * relative n (∏ j ∈ S, v j) := by
    simp only [belowProductWalls, mem_filter, hmem, true_and, not_lt]
    unfold knotExponent relative
    rw [div_le_iff₀ hden, mul_comm (Real.log (↑(∏ j ∈ S, v j) : ℝ) / Real.log n)]
  exact decide_eq_decide.mpr he

def singleRatioKey (g : Grid) (k : ℕ) (hits : Finset (Finset (Fin (k + 1)) × ℝ)) : Key :=
  if k = 0 then .constant else
    .typeI (List.ofFn fun i : Fin k ↦ decodeProductBin g {i.succ} g.primeKnots hits - 1)
      (if k = 1 ∨ g.aggregateKnots = [] then none
        else some (decodeProductBin g (singleMarkedSlots k) g.aggregateKnots hits))

theorem singleRatioKey_eq (g : Grid) (hg : 0 < g.denominator) {k n d : ℕ}
    (hn : 1 < n) (hd : d ∣ n) (hk : d.primeFactorsList.length = k) :
    singleRatioKey g k (belowProductWalls (singleRatioWalls g k) n (singlePrimeLabels k n d)) =
      if k = 0 then Key.constant else Key.typeI (markCells g n d) (aggregateCell g n d) := by
  by_cases h : k = 0
  · simp [singleRatioKey, h]
  · simp only [singleRatioKey, if_neg h]
    let v := singlePrimeLabels k n d
    have hcell (i : Fin k) :
        decodeProductBin g {i.succ} g.primeKnots (belowProductWalls (singleRatioWalls g k) n v) - 1 =
          g.primeCell (relative n (orderedPrimeLabels k d i)) := by
      have hsub : tagProductKnots g {i.succ} g.primeKnots ⊆ singleRatioWalls g k := by
        intro w hw
        exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hw⟩)
      rw [decodeProductBin_eq g hg _ n v _ _ hsub, prod_singleton]
      rfl
    have hlist : (List.ofFn fun i : Fin k ↦
        decodeProductBin g {i.succ} g.primeKnots (belowProductWalls (singleRatioWalls g k) n v) - 1) = markCells g n d := by
      simp_rw [hcell]
      rw [markCells_eq_map g (Nat.one_lt_cast.mpr hn), ← ofFn_orderedPrimeLabels hk, List.map_ofFn]
      rfl
    have hag := decodeProductBin_eq g hg (singleMarkedSlots k) n v g.aggregateKnots (singleRatioWalls g k)
      (by exact subset_union_right)
    have hp : (∏ j ∈ singleMarkedSlots k, v j) = d := prod_marked_singlePrimeLabels (zero_lt_one.trans hn) hd hk
    rw [hp] at hag
    rw [hlist, aggregateCell, hk, hag]

def singleSliceWindows (g : Grid) (k : ℕ) (I : ℝ × ℝ) : Finset (BranchLogForm (k + 1)) :=
  {outputLogWindow (k + 1) 1 true true, outputLogWindow (k + 1) I.1 true true,
    outputLogWindow (k + 1) I.2 false false} ∪
    if k = 0 then ∅ else
      {ratioLogWindow 0 0 true true,
        productRatioLogWindow (singleMarkedSlots k) (knotExponent g g.typeILimit) false true}

theorem singleSliceWindows_holds (g : Grid) (hg : 0 < g.denominator) {k n d : ℕ} (I : ℝ × ℝ)
    (hIl : 0 < I.1) (hIr : 0 < I.2) (hn : 1 < n) (hd : d ∣ n) (hk : d.primeFactorsList.length = k) :
    (∀ f ∈ singleSliceWindows g k I, f.Holds n (singlePrimeLabels k n d)) ↔
      outputTest I n ∧ (k = 0 ∨ d < n ∧ below g g.typeILimit n d) := by
  have hn₀ := zero_lt_one.trans hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn₀
  have hco : 1 < n / d ↔ d < n := by
    have hn' := Nat.mul_div_cancel' hd
    constructor
    · intro h
      have hs := Nat.mul_lt_mul_of_pos_left h hd₀
      simpa only [Nat.mul_one, hn'] using hs
    · intro h
      by_contra! he
      have hq := Nat.div_pos (Nat.le_of_dvd hn₀ hd) hd₀
      have hr : n / d = 1 := by omega
      rw [hr, Nat.mul_one] at hn'
      exact h.ne hn'
  have hside : 0 < Real.log ((n / d : ℕ) : ℝ) / Real.log n ↔ d < n := by
    rw [lt_div_iff₀ hlog, zero_mul, Real.log_pos_iff (Nat.cast_nonneg _), Nat.one_lt_cast, hco]
  have hbelow : Real.log (d : ℝ) / Real.log n < knotExponent g g.typeILimit ↔ below g g.typeILimit n d := by
    unfold knotExponent below relative
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hg), mul_comm (Real.log (d : ℝ) / Real.log n)]
  have hv := singlePrimeLabels_pos hn₀ hd hk
  have hf : (∏ j ∈ singleMarkedSlots k, (singlePrimeLabels k n d j : ℝ)) = d := by
    rw [singleMarkedSlots, ← Nat.cast_prod, prod_marked_singlePrimeLabels hn₀ hd hk]
  have hzero : singlePrimeLabels k n d 0 = n / d := rfl
  by_cases h : k = 0 <;>
    simp [singleSliceWindows, h, forall_mem_union, forall_mem_insert,
      outputLogWindow_holds hn₀ hIl,
      outputLogWindow_holds hn₀ hIr, outputLogWindow_holds hn₀ zero_lt_one,
      ratioLogWindow_holds hn, productRatioLogWindow_holds hn _ _ _ _ _ (fun j _ ↦ hv j),
      hzero, hf, hside, hbelow, outputTest, and_assoc, and_left_comm, and_comm]

#print axioms singleRatioKey_eq
#print axioms singleSliceWindows_holds

end

end GoldbachT12.B1
