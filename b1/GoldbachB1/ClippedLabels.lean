import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic

/-! Exact multiplicities when the lowest prime label is refined into two labels. -/

namespace GoldbachT12.B1

def refinedCellChoices : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 => [n + 2]

theorem count_refinedCellChoices (old new : ℕ) :
    (refinedCellChoices old).count new = if new - 1 = old then 1 else 0 := by
  cases old with
  | zero =>
    rcases new with _ | _ | n <;> simp [refinedCellChoices]
  | succ old =>
    rcases new with _ | _ | n
    · simp [refinedCellChoices]
    · simp [refinedCellChoices]
    · change ([old + 2] : List ℕ).count (n + 2) = if n + 1 = old + 1 then 1 else 0
      by_cases he : old = n
      · subst n
        simp
      · have hn : n ≠ old := Ne.symm he
        simp [he, hn]

def refinedCellListChoices : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (refinedCellChoices n).flatMap fun j => (refinedCellListChoices ns).map (j :: ·)

private theorem count_cons_map (a j : ℕ) (as : List ℕ) (xs : List (List ℕ)) :
    (xs.map (j :: ·)).count (a :: as) = if j = a then xs.count as else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hj : j = a
    · subst j
      simp [List.count_cons, ih]
    · simp [hj, ih]

theorem count_refinedCellListChoices (old new : List ℕ) :
    (refinedCellListChoices old).count new = if new.map (· - 1) = old then 1 else 0 := by
  induction old generalizing new with
  | nil => cases new <;> simp [refinedCellListChoices]
  | cons a as ih =>
    cases new with
    | nil =>
      simp only [refinedCellListChoices, List.count_flatMap, Function.comp_def]
      cases a <;> simp [refinedCellChoices, List.count_eq_countP, List.countP_map]
    | cons b bs =>
      have h (j : ℕ) : ((refinedCellListChoices as).map (j :: ·)).count (b :: bs) =
          if j = b then (if bs.map (· - 1) = as then 1 else 0) else 0 := by
        rw [count_cons_map, ih]
      rw [refinedCellListChoices, List.count_flatMap]
      simp only [Function.comp_def, h, List.map_cons, List.cons.injEq]
      by_cases htail : bs.map (· - 1) = as
      · simp only [htail, if_true, and_true]
        have he := count_refinedCellChoices a b
        cases a <;> simpa [refinedCellChoices, List.count_cons, Nat.add_comm] using he
      · cases a <;> simp [refinedCellChoices, htail]

/-- Coalescing the two lowest labels commutes with sorting the prime labels
in a Type I key. -/
theorem sub_one_insertionSort (cells : List ℕ) :
    (cells.insertionSort (· ≤ ·)).map (· - 1) = (cells.map (· - 1)).insertionSort (· ≤ ·) := by
  have hPerm := (List.perm_insertionSort (· ≤ ·) cells).map (· - 1)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (List.pairwise_insertionSort (· ≤ ·) _) ?_
  · exact (List.pairwise_insertionSort (· ≤ ·) cells).map _ (fun _ _ h => Nat.sub_le_sub_right h 1)
  · exact hPerm.trans (List.perm_insertionSort (· ≤ ·) (cells.map (· - 1))).symm

#print axioms count_refinedCellChoices
#print axioms count_refinedCellListChoices
#print axioms sub_one_insertionSort

end GoldbachT12.B1
