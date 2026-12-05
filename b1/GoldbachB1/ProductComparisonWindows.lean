import GoldbachB1.ProductLogWindows

/-! The finite set of strict product comparisons determines the affine branch. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def belowProductWalls {k : ℕ} (walls : Finset (Finset (Fin k) × ℝ)) (n : ℕ) (v : Fin k → ℕ) :
    Finset (Finset (Fin k) × ℝ) :=
  walls.filter fun w ↦ Real.log (↑(∏ j ∈ w.1, v j) : ℝ) / Real.log n < w.2

def productComparisonWindows {k : ℕ} (walls hits : Finset (Finset (Fin k) × ℝ)) :
    Finset (BranchLogForm k) :=
  walls.image fun w ↦ if w ∈ hits then productRatioLogWindow w.1 w.2 false true
    else productRatioLogWindow w.1 w.2 true false

theorem productComparisonWindows_holds {k n : ℕ} (hn : 1 < n) (v : Fin k → ℕ) (hv : ∀ j, 0 < v j)
    (walls hits : Finset (Finset (Fin k) × ℝ)) (hh : hits ⊆ walls) :
    (∀ g ∈ productComparisonWindows walls hits, g.Holds n v) ↔ hits = belowProductWalls walls n v := by
  let f (w : Finset (Fin k) × ℝ) := if w ∈ hits then productRatioLogWindow w.1 w.2 false true
    else productRatioLogWindow w.1 w.2 true false
  have test (w : Finset (Fin k) × ℝ) : (f w).Holds n v ↔
      ((w ∈ hits) ↔ Real.log (↑(∏ j ∈ w.1, v j) : ℝ) / Real.log n < w.2) := by
    by_cases h : w ∈ hits <;> simp [f, h, productRatioLogWindow_holds hn _ _ _ _ v (fun j _ ↦ hv j)]
  constructor
  · intro h
    ext w
    by_cases hw : w ∈ walls
    · exact (test w).mp (h (f w) (mem_image_of_mem f hw)) |>.trans (by simp [belowProductWalls, hw])
    · exact ⟨fun hin ↦ (hw (hh hin)).elim, fun hin ↦ (hw (mem_filter.mp hin).1).elim⟩
  · intro h g hg
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hg
    exact (test w).mpr (by rw [h]; simp [belowProductWalls, hw])

theorem sum_productComparisonWindows {R : Type*} [AddCommMonoid R] {k n : ℕ}
    (hn : 1 < n) (v : Fin k → ℕ) (hv : ∀ j, 0 < v j) (walls : Finset (Finset (Fin k) × ℝ))
    (extra : Finset (BranchLogForm k)) (value : Finset (Finset (Fin k) × ℝ) → R) :
    (∑ hits ∈ walls.powerset,
        if ∀ g ∈ extra ∪ productComparisonWindows walls hits, g.Holds n v then value hits else 0) =
      if ∀ g ∈ extra, g.Holds n v then value (belowProductWalls walls n v) else 0 := by
  let h := belowProductWalls walls n v
  have hsub : h ⊆ walls := filter_subset _ _
  have he (q : Finset (Finset (Fin k) × ℝ)) (hq : q ⊆ walls) :
      (∀ g ∈ extra ∪ productComparisonWindows walls q, g.Holds n v) ↔
        (∀ g ∈ extra, g.Holds n v) ∧ q = h := by
    rw [forall_mem_union, productComparisonWindows_holds hn v hv walls q hq]
  rw [sum_eq_single_of_mem h (mem_powerset.mpr hsub)]
  · simp only [he h hsub, and_true]
    rfl
  · intro q hq hne
    simp only [he q (mem_powerset.mp hq), hne, and_false, if_false]

#print axioms sum_productComparisonWindows

end

end GoldbachT12.B1
