import Goldbach.SieveRangePiecesAuxBasic

/-! Change the summation range to the reduced scale before using the existing
dyadic partition. -/

open Finset Goldbach
open scoped Classical

namespace GoldbachT12.B1

theorem sum_threeFactors_of_support {α R : Type*} [AddCommMonoid R] {s t : Finset α}
    (hst : s ⊆ t) (F : α → α → α → R)
    (hF : ∀ a b c, F a b c ≠ 0 → a ∈ s ∧ b ∈ s ∧ c ∈ s) :
    (∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, F a b c) = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F a b c := by
  calc
    _ = ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ t, F a b c := by
      symm
      exact sum_subset hst fun a _ ha ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦
        not_not.mp fun h ↦ ha (hF a b c h).1
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, F a b c := by
      refine sum_congr rfl fun a _ ↦ ?_
      symm
      exact sum_subset hst fun b _ hb ↦ sum_eq_zero fun c _ ↦ not_not.mp fun h ↦ hb (hF a b c h).2.1
    _ = _ := by
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      symm
      exact sum_subset hst fun c _ hc ↦ not_not.mp fun h ↦ hc (hF a b c h).2.2

private theorem sum_dyadic_filter (Y' : ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 (Y Y'), F n) =
      ∑ D ∈ srSides Y', ∑ n ∈ (Icc 1 (Y Y')).filter (· ∈ J_N D), F n := by
  let s := Icc 1 (Y Y')
  let G n := if n ∈ s then F n else 0
  calc
    _ = ∑ n ∈ s, G n := sum_congr rfl fun _ hn ↦ (if_pos hn).symm
    _ = ∑ D ∈ srSides Y', ∑ n ∈ J_N D, G n :=
      SieveRangePieces.sum_dyadic Y' G fun _ hn ↦ if_neg hn
    _ = _ := by
      refine sum_congr rfl fun D _ ↦ ?_
      rw [show (s.filter (· ∈ J_N D)) = (J_N D).filter (· ∈ s) by
        ext n; simp only [mem_filter, and_comm], sum_filter]

theorem sum_threeFactors_dyadic (Y' : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc 1 (Y Y'), ∑ u ∈ Icc 1 (Y Y'), ∑ v ∈ Icc 1 (Y Y'), F q u v) =
      ∑ D ∈ srSides Y', ∑ Q ∈ srSides Y', ∑ R ∈ srSides Y',
        ∑ q ∈ (Icc 1 (Y Y')).filter (· ∈ J_N D), ∑ u ∈ (Icc 1 (Y Y')).filter (· ∈ J_N Q),
          ∑ v ∈ (Icc 1 (Y Y')).filter (· ∈ J_N R), F q u v := by
  let s := Icc 1 (Y Y')
  let d (D : ℕ) := s.filter (· ∈ J_N D)
  rw [sum_dyadic_filter Y' (fun q ↦ ∑ u ∈ s, ∑ v ∈ s, F q u v)]
  refine sum_congr rfl fun D _ ↦ ?_
  have hu (q : ℕ) : (∑ u ∈ s, ∑ v ∈ s, F q u v) =
      ∑ Q ∈ srSides Y', ∑ u ∈ d Q, ∑ v ∈ s, F q u v :=
    sum_dyadic_filter Y' (fun u ↦ ∑ v ∈ s, F q u v)
  simp_rw [hu]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ ↦ ?_
  calc
    _ = ∑ q ∈ d D, ∑ u ∈ d Q, ∑ R ∈ srSides Y', ∑ v ∈ d R, F q u v := by
      exact sum_congr rfl fun q _ ↦ sum_congr rfl fun u _ ↦ sum_dyadic_filter Y' (F q u)
    _ = ∑ q ∈ d D, ∑ R ∈ srSides Y', ∑ u ∈ d Q, ∑ v ∈ d R, F q u v := by
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm

#print axioms sum_threeFactors_of_support
#print axioms sum_threeFactors_dyadic

end GoldbachT12.B1
