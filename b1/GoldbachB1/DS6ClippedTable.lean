import GoldbachB1.ClippedLabels
import Goldbach.DoubleSieve6Defs

/-! Pull back the original DS6 table coefficients to the refined prime cells. -/

open Goldbach.DS6

namespace GoldbachT12.B1

def coarsenClippedKey : Key → Key
  | .constant => .constant
  | .typeI cells aggregate => .typeI (cells.map (· - 1)) aggregate
  | .full cell => .full (cell - 1)
  | .split cell lo hi => .split (cell - 1) lo hi

def refinedKeyChoices : Key → List Key
  | .constant => [.constant]
  | .typeI cells aggregate => (refinedCellListChoices cells).map fun cs => .typeI cs aggregate
  | .full cell => (refinedCellChoices cell).map .full
  | .split cell lo hi => (refinedCellChoices cell).map fun c => .split c lo hi

private theorem count_map_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hbeq : (f b == f a) ↔ (b == a) :=
      beq_iff_eq.trans (hf.eq_iff.trans beq_iff_eq.symm)
    simp only [List.map_cons, List.count_cons, ih, hbeq]

/-- Each refined key occurs exactly once in the expansion of its original
key, including when the key contains several copies of the old lowest cell. -/
theorem count_refinedKeyChoices (old new : Key) :
    (refinedKeyChoices old).count new = if coarsenClippedKey new = old then 1 else 0 := by
  cases old <;> cases new <;>
    simp [refinedKeyChoices, coarsenClippedKey, List.count_eq_zero, List.mem_map]
  case typeI.typeI oldCells oldAggregate newCells newAggregate =>
    by_cases h : newAggregate = oldAggregate
    · subst newAggregate
      rw [count_map_injective (fun _ _ he => Key.typeI.inj he |>.1)]
      simpa only [eq_self_iff_true, and_true] using count_refinedCellListChoices oldCells newCells
    · have hz : ((refinedCellListChoices oldCells).map fun cs => Key.typeI cs oldAggregate).count
          (.typeI newCells newAggregate) = 0 := by
        apply List.count_eq_zero.mpr
        rintro hm
        obtain ⟨_, _, he⟩ := List.mem_map.mp hm
        exact h (Key.typeI.inj he).2.symm
      rw [hz]
      simp [h]
  case full.full oldCell newCell =>
    rw [count_map_injective (fun _ _ he => Key.full.inj he), count_refinedCellChoices]
  case split.split oldCell oldLo oldHi newCell newLo newHi =>
    by_cases hl : newLo = oldLo
    · subst newLo
      by_cases hh : newHi = oldHi
      · subst newHi
        rw [count_map_injective (fun _ _ he => (Key.split.inj he).1)]
        simpa only [eq_self_iff_true, and_true, true_and] using count_refinedCellChoices oldCell newCell
      · have hz : ((refinedCellChoices oldCell).map fun c => Key.split c oldLo oldHi).count
            (.split newCell oldLo newHi) = 0 := by
          apply List.count_eq_zero.mpr
          rintro hm
          obtain ⟨_, _, he⟩ := List.mem_map.mp hm
          exact hh (Key.split.inj he).2.2.symm
        rw [hz]
        simp [hh]
    · have hz : ((refinedCellChoices oldCell).map fun c => Key.split c oldLo oldHi).count
          (.split newCell newLo newHi) = 0 := by
        apply List.count_eq_zero.mpr
        rintro hm
        obtain ⟨_, _, he⟩ := List.mem_map.mp hm
        exact hl (Key.split.inj he).2.1.symm
      rw [hz]
      simp [hl]

def clippedTable (D : Table) : Table :=
  ⟨D.scale, D.entries.flatMap fun entry => (refinedKeyChoices entry.1).map fun key => (key, entry.2)⟩

theorem clippedTable_valid {D : Table} (hD : D.Valid) : (clippedTable D).Valid := hD

private theorem sum_weighted_key (keys : List Key) (target : Key) (z : ℤ) :
    (keys.map fun key => if key = target then z else 0).sum = (keys.count target : ℤ) * z := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    by_cases h : key = target <;> simp [h, ih, add_mul, add_comm]

/-- Pullback preserves the coefficient of every key, including duplicate
entries of the original table. -/
theorem clippedTable_coeff (D : Table) (key : Key) :
    (clippedTable D).coeff key = D.coeff (coarsenClippedKey key) := by
  have hEntry (entry : Key × ℤ) :
      ((refinedKeyChoices entry.1).map (fun k => if k = key then entry.2 else 0)).sum =
        if entry.1 = coarsenClippedKey key then entry.2 else 0 := by
    rw [sum_weighted_key, count_refinedKeyChoices]
    by_cases h : coarsenClippedKey key = entry.1
    · simp [h]
    · have hr : entry.1 ≠ coarsenClippedKey key := Ne.symm h
      simp [h, hr]
  unfold clippedTable Table.coeff
  induction D.entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons]
    rw [hEntry, ih]

#print axioms count_refinedKeyChoices
#print axioms clippedTable_valid
#print axioms clippedTable_coeff

end GoldbachT12.B1
