import GoldbachB1.LogBranchWindows

/-! A finite family of divisor-ratio tests is encoded by its strict comparisons.
Every labelled factorization belongs to a unique affine window. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def belowRatioWalls {d : ℕ} (walls : Finset (Fin d × ℝ)) (n : ℕ) (v : Fin d → ℕ) :
    Finset (Fin d × ℝ) :=
  walls.filter fun w ↦ Real.log (v w.1) / Real.log n < w.2

def comparisonRatioWindows {d : ℕ} (walls hits : Finset (Fin d × ℝ)) : Finset (BranchLogForm d) :=
  walls.image fun w ↦ if w ∈ hits then ratioLogWindow w.1 w.2 false true
    else ratioLogWindow w.1 w.2 true false

theorem comparisonRatioWindows_holds {d n : ℕ} (hn : 1 < n) (v : Fin d → ℕ)
    (walls hits : Finset (Fin d × ℝ)) (hh : hits ⊆ walls) :
    (∀ g ∈ comparisonRatioWindows walls hits, g.Holds n v) ↔ hits = belowRatioWalls walls n v := by
  constructor
  · intro h
    ext w
    by_cases hw : w ∈ walls
    · have hg := h _ (mem_image_of_mem (fun w ↦ if w ∈ hits then ratioLogWindow w.1 w.2 false true
          else ratioLogWindow w.1 w.2 true false) hw)
      by_cases hmem : w ∈ hits
      · simp only [if_pos hmem, ratioLogWindow_holds hn, Bool.false_eq_true, if_false, Bool.true_eq, if_true] at hg
        exact ⟨fun _ ↦ mem_filter.mpr ⟨hw, hg⟩, fun _ ↦ hmem⟩
      · simp only [if_neg hmem, ratioLogWindow_holds hn, Bool.true_eq, if_true, Bool.false_eq_true, if_false] at hg
        exact ⟨fun h' ↦ (hmem h').elim, fun h' ↦ (not_lt_of_ge hg (mem_filter.mp h').2).elim⟩
    · exact ⟨fun h' ↦ (hw (hh h')).elim, fun h' ↦ (hw (mem_filter.mp h').1).elim⟩
  · intro h g hg
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hg
    rw [h]
    by_cases hb : Real.log (v w.1) / Real.log n < w.2
    · have hs : w ∈ belowRatioWalls walls n v := mem_filter.mpr ⟨hw, hb⟩
      rw [if_pos hs, ratioLogWindow_holds hn]
      exact hb
    · have hs : w ∉ belowRatioWalls walls n v := fun H ↦ hb (mem_filter.mp H).2
      rw [if_neg hs, ratioLogWindow_holds hn]
      exact le_of_not_gt hb

theorem sum_comparisonRatioWindows {R : Type*} [AddCommMonoid R] {d n : ℕ}
    (hn : 1 < n) (v : Fin d → ℕ) (walls : Finset (Fin d × ℝ))
    (extra : Finset (BranchLogForm d)) (value : Finset (Fin d × ℝ) → R) :
    (∑ hits ∈ walls.powerset,
        if ∀ g ∈ extra ∪ comparisonRatioWindows walls hits, g.Holds n v then value hits else 0) =
      if ∀ g ∈ extra, g.Holds n v then value (belowRatioWalls walls n v) else 0 := by
  let h := belowRatioWalls walls n v
  have hsub : h ⊆ walls := filter_subset _ _
  have he (q : Finset (Fin d × ℝ)) (hq : q ⊆ walls) :
      (∀ g ∈ extra ∪ comparisonRatioWindows walls q, g.Holds n v) ↔
        (∀ g ∈ extra, g.Holds n v) ∧ q = h := by
    rw [forall_mem_union, comparisonRatioWindows_holds hn v walls q hq]
  rw [sum_eq_single_of_mem h (mem_powerset.mpr hsub)]
  · simp only [he h hsub, and_true]
    rfl
  · intro q hq hne
    simp only [he q (mem_powerset.mp hq), hne, and_false, if_false]

#print axioms comparisonRatioWindows_holds
#print axioms sum_comparisonRatioWindows

end

end GoldbachT12.B1
