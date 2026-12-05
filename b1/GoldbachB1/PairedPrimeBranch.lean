import GoldbachB1.DivisorLabels
import Goldbach.SieveRangeDefs
import GoldbachT12.L16.BranchErrors

/-! Express an ordered short-prime rectangle as an L16 branch with two rough cofactors. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def pairedPrimeBranch (windows : Finset (BranchLogForm 3)) (scale : ℂ) : RoughPrimeBranch 3 2 where
  slot i := if i = 0 then 1 else 2
  slot_injective := by
    intro i hi j hj hij
    change i < 2 at hi
    change j < 2 at hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> norm_num at hij ⊢
    all_goals
      have he := congrArg Fin.val hij
      norm_num at he
  marked := {0}
  partition := by
    intro j
    fin_cases j
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by decide, rfl⟩
    · exact Or.inr ⟨1, by decide, rfl⟩
  marked_disjoint := by
    intro i _
    by_cases h : i = 0 <;> simp [h]
  windows := windows
  scale := scale

/-- The ordered divisor pair appearing in the DS6 comparison table. -/
def pairedPrimeLabels (n p u : ℕ) : Fin 3 → ℕ :=
  Fin.cons p (Fin.cons u (fun _ ↦ (n / p) / u))

theorem cast_roughIndicator_eq_srPhi (Z n : ℕ) :
    (roughIndicator (Z : ℝ) n : ℂ) = (Goldbach.srPhi Z n : ℂ) := by
  have he : Rough (Z : ℝ) n ↔ 0 < n ∧ ∀ q ∈ n.primeFactors, Z ≤ q := by
    simp only [Rough, Nat.pos_iff_ne_zero, Nat.cast_le]
  by_cases h : Rough (Z : ℝ) n
  · simp only [roughIndicator, Goldbach.srPhi, if_pos h, if_pos (he.mp h), Int.cast_one, Complex.ofReal_one]
  · simp only [roughIndicator, Goldbach.srPhi, if_neg h, if_neg (fun h' ↦ h (he.mpr h')),
      Int.cast_zero, Complex.ofReal_zero]

theorem pairedPrimeBranch_originalWeight {n Z : ℕ} (hn : 0 < n) (hsf : Squarefree n)
    (windows : Finset (BranchLogForm 3)) (scale : ℂ) :
    (pairedPrimeBranch windows scale).originalWeight Z n =
      ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
        (if Z ≤ p ∧ ∀ g ∈ windows, g.Holds n (pairedPrimeLabels n p u) then scale else 0) *
          ((Goldbach.srPhi Z u : ℂ) * (Goldbach.srPhi Z ((n / p) / u) : ℂ)) := by
  classical
  have hP : n.divisors.filter Nat.Prime = n.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, and_comm]
  rw [RoughPrimeBranch.originalWeight, if_pos hsf, roughPart, sum_factorLabels_three hn, ← hP, sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hprime : p.Prime
  · rw [if_pos hprime]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [pairedPrimeBranch, RoughPrimeBranch.coefficient, RoughPrimeBranch.markedCondition,
      mem_singleton, forall_eq, Fin.cons_zero, hprime, true_and, Nat.cast_le,
      prod_range_succ, prod_range_zero, if_true, if_false, Nat.one_ne_zero, one_mul]
    change (if Z ≤ p ∧ ∀ g ∈ windows, g.Holds n (pairedPrimeLabels n p u) then scale else 0) *
      ((roughIndicator (Z : ℝ) u : ℂ) * (roughIndicator (Z : ℝ) ((n / p) / u) : ℂ)) = _
    rw [cast_roughIndicator_eq_srPhi, cast_roughIndicator_eq_srPhi]
  · rw [if_neg hprime]
    apply sum_eq_zero
    intro u _
    simp [pairedPrimeBranch, RoughPrimeBranch.coefficient, RoughPrimeBranch.markedCondition, hprime]

#print axioms pairedPrimeBranch_originalWeight

end

end GoldbachT12.B1
