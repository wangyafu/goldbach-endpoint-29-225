import GoldbachB1.OrderedPrimeLabels
import GoldbachB1.PairedPrimeBranch
import GoldbachB1.ProductLogWindows

/-! The Type I divisor and its cofactor form an L16 branch with one rough slot. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

noncomputable section

def singlePrimeBranch {k : ℕ} (W : Finset (BranchLogForm (k + 1))) (scale : ℂ) :
    RoughPrimeBranch (k + 1) 1 where
  slot _ := 0
  slot_injective := by
    intro i hi j hj _
    change i < 1 at hi
    change j < 1 at hj
    omega
  marked := univ.erase 0
  partition := by
    intro j
    by_cases h : j = 0
    · exact Or.inr ⟨0, by decide, h.symm⟩
    · exact Or.inl (mem_erase.mpr ⟨h, mem_univ _⟩)
  marked_disjoint := by
    intro _ _
    simp
  windows := orderedTailWindows k ∪ W
  scale := scale

def singlePrimeLabels (k n d : ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons (n / d) (orderedPrimeLabels k d)

private theorem singlePrimeBranch_markedCondition {k : ℕ} (W : Finset (BranchLogForm (k + 1)))
    (scale : ℂ) (Z u : ℕ) (v : Fin k → ℕ) :
    (singlePrimeBranch W scale).markedCondition Z (Fin.cons u v) ↔
      (∀ j, Nat.Prime (v j)) ∧ (∀ j, Z ≤ v j) := by
  unfold RoughPrimeBranch.markedCondition
  simp only [singlePrimeBranch, mem_erase, mem_univ, and_true, Nat.cast_le]
  rw [Fin.forall_fin_succ]
  simp [Fin.succ_ne_zero, Fin.cons_succ, forall_and]

theorem singlePrimeBranch_cofactor_sum {k n Z : ℕ} (hn : 0 < n)
    (W : Finset (BranchLogForm (k + 1))) (scale : ℂ) (F : ℕ → ℂ) :
    (∑ v ∈ factorLabels (k + 1) n, (singlePrimeBranch W scale).coefficient Z n v * F (v 0)) =
      ∑ d ∈ n.divisors,
        if d.primeFactorsList.length = k ∧ ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d)
        then scale * ((Goldbach.srPhi Z d : ℂ) * F (n / d)) else 0 := by
  rw [sum_factorLabels_cons hn]
  let value (d : ℕ) := if d.primeFactorsList.length = k ∧ ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d)
        then scale * ((Goldbach.srPhi Z d : ℂ) * F (n / d)) else 0
  change (∑ u ∈ n.divisors, ∑ v ∈ factorLabels k (n / u), _) = ∑ d ∈ n.divisors, value d
  calc
    _ = ∑ u ∈ n.divisors, value (n / u) := by
      refine sum_congr rfl fun u hu ↦ ?_
      have hdu := Nat.dvd_of_mem_divisors hu
      have hd : 0 < n / u := Nat.div_pos (Nat.le_of_dvd hn hdu) (Nat.pos_of_dvd_of_pos hdu hn)
      have hco : n / (n / u) = u := Nat.div_div_self hdu hn.ne'
      let f (v : Fin k → ℕ) : ℂ :=
        (if (∀ j, Z ≤ v j) ∧ ∀ g ∈ W, g.Holds n (Fin.cons u v) then scale else 0) * F u
      trans ∑ v ∈ factorLabels k (n / u), if Monotone v ∧ (∀ j, Nat.Prime (v j)) then f v else 0
      · refine sum_congr rfl fun v hv ↦ ?_
        have hmem : Fin.cons u v ∈ factorLabels (k + 1) n := by
          refine mem_factorLabels.mpr ⟨?_, Or.inl hn.ne'⟩
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, (mem_factorLabels.mp hv).1]
          exact Nat.mul_div_cancel' hdu
        have horder : (∀ g ∈ (singlePrimeBranch W scale).windows, g.Holds n (Fin.cons u v)) ↔
            Monotone v ∧ ∀ g ∈ W, g.Holds n (Fin.cons u v) := by
          change (∀ g ∈ orderedTailWindows k ∪ W, g.Holds n (Fin.cons u v)) ↔ _
          rw [forall_mem_union, orderedTailWindows_holds _ (factorLabels_pos hn hmem), Fin.tail_cons]
        simp only [RoughPrimeBranch.coefficient, singlePrimeBranch_markedCondition, horder]
        simp only [singlePrimeBranch, Fin.cons_zero, f]
        by_cases ho : Monotone v <;> by_cases hp : ∀ j, Nat.Prime (v j) <;> simp [ho, hp]
      · rw [sum_sorted_prime_factorLabels hd]
        by_cases hlen : (n / u).primeFactorsList.length = k
        · simp only [hlen, if_true, value, true_and, f, singlePrimeLabels, hco,
            orderedPrimeLabels_ge_iff hlen]
          by_cases hZ : ∀ p ∈ (n / u).primeFactors, Z ≤ p
          · have hPhi : Goldbach.srPhi Z (n / u) = 1 := if_pos ⟨hd, hZ⟩
            simp only [hZ, true_and, hPhi, Complex.ofReal_one, one_mul]
            split <;> simp_all
          · have hPhi : Goldbach.srPhi Z (n / u) = 0 := if_neg (fun h ↦ hZ h.2)
            simp only [hZ, false_and, if_false, hPhi, Complex.ofReal_zero, zero_mul, mul_zero, ite_self]
        · simp [hlen, value]
    _ = _ := by
      refine sum_bij' (fun u _ ↦ n / u) (fun d _ ↦ n / d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · exact fun u hu ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu), hn.ne'⟩
      · exact fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
      · exact fun u hu ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hn.ne'
      · exact fun d hd ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'

theorem singlePrimeBranch_originalWeight {k n Z : ℕ} (hn : 0 < n) (hsf : Squarefree n)
    (W : Finset (BranchLogForm (k + 1))) (scale : ℂ) :
    (singlePrimeBranch W scale).originalWeight Z n =
      ∑ d ∈ n.divisors,
        if d.primeFactorsList.length = k ∧ ∀ g ∈ W, g.Holds n (singlePrimeLabels k n d)
        then scale * ((Goldbach.srPhi Z d : ℂ) * (Goldbach.srPhi Z (n / d) : ℂ)) else 0 := by
  rw [RoughPrimeBranch.originalWeight, if_pos hsf, roughPart]
  simp only [prod_range_one, singlePrimeBranch, cast_roughIndicator_eq_srPhi]
  exact singlePrimeBranch_cofactor_sum hn W scale (fun j ↦ Goldbach.srPhi Z j)

#print axioms singlePrimeBranch_cofactor_sum
#print axioms singlePrimeBranch_originalWeight

end

end GoldbachT12.B1
