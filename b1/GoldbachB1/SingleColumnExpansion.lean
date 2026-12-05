import GoldbachB1.SinglePrimeBranch
import GoldbachB1.ProductComparisonWindows

/-! Combine the affine branches of a Type I column at fixed marked degree. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

theorem singlePrimeLabels_pos {n d k : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hk : d.primeFactorsList.length = k) : ∀ j, 0 < singlePrimeLabels k n d j := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  have he := (orderedPrimeLabels_spec hd' hk).2.2
  refine Fin.cases ?_ (fun j ↦ ?_)
  · exact Nat.div_pos (Nat.le_of_dvd hn hd) hd'
  · exact (he j).pos

theorem prod_marked_singlePrimeLabels {n d k : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hk : d.primeFactorsList.length = k) :
    (∏ j ∈ (univ : Finset (Fin (k + 1))).erase 0, singlePrimeLabels k n d j) = d := by
  let v := singlePrimeLabels k n d
  have he := mul_prod_erase (univ : Finset (Fin (k + 1))) v (mem_univ (0 : Fin (k + 1)))
  rw [Fin.prod_univ_succ] at he
  apply Nat.eq_of_mul_eq_mul_left (singlePrimeLabels_pos hn hd hk 0)
  exact he.trans (by
    change v 0 * (∏ j : Fin k, orderedPrimeLabels k d j) = v 0 * d
    rw [← List.prod_ofFn, ofFn_orderedPrimeLabels hk,
      Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd hn).ne'])

theorem sum_singlePrimeBranch_originalWeight {k n Z : ℕ} (hn : 1 < n) (hsf : Squarefree n)
    (walls : Finset (Finset (Fin (k + 1)) × ℝ)) (extra : Finset (BranchLogForm (k + 1)))
    (value : Finset (Finset (Fin (k + 1)) × ℝ) → ℂ) :
    (∑ hits ∈ walls.powerset,
        (singlePrimeBranch (extra ∪ productComparisonWindows walls hits) (value hits)).originalWeight Z n) =
      ∑ d ∈ n.divisors,
        let v := singlePrimeLabels k n d
        if d.primeFactorsList.length = k ∧ ∀ g ∈ extra, g.Holds n v then
          value (belowProductWalls walls n v) * ((Goldbach.srPhi Z d : ℂ) * (Goldbach.srPhi Z (n / d) : ℂ))
        else 0 := by
  simp only [singlePrimeBranch_originalWeight (zero_lt_one.trans hn) hsf]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  by_cases hk : d.primeFactorsList.length = k
  · have hv := singlePrimeLabels_pos (zero_lt_one.trans hn) (Nat.dvd_of_mem_divisors hd) hk
    have hmul (P : Prop) [Decidable P] (a b : ℂ) :
        (if P then a * b else 0) = (if P then a else 0) * b := by split <;> simp_all
    simp only [hk, true_and, hmul, ← sum_mul]
    rw [sum_productComparisonWindows hn _ hv]
  · simp [hk]

#print axioms prod_marked_singlePrimeLabels
#print axioms sum_singlePrimeBranch_originalWeight

end

end GoldbachT12.B1
