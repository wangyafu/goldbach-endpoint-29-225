import GoldbachB1.PairedFreePrefix
import GoldbachB1.StepVarianceTransfer
import Goldbach.DoubleSieve6PiecesFactorizations

/-! Separate the two prefix variables before freezing the DS6 output intervals. -/

open Finset Goldbach Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16 L22

noncomputable section

def pairedFreeAtom (W : Finset (BranchLogForm 3)) (scale : ℂ) (z H : ℝ) (Z : ℕ)
    (α : ℝ) (q a b u v : ℕ) : ℂ :=
  let n := q * (a * u) * (b * v)
  if q.Prime ∧ Z ≤ q ∧ ∀ g ∈ W, g.Holds n (pairedPrimeLabels n q (a * u)) then
    scale * (singlePrefixFactor z H a * singlePrefixFactor z H b) * Goldbach.e ((n : ℝ) * α)
  else 0

theorem pairedFree_reindex (W : Finset (BranchLogForm 3)) (scale : ℂ) (z H : ℝ) (Z X : ℕ) (α : ℝ) :
    finiteTransform X (productFreePart (pairedPrimeBranch W scale) z H Z) (α : Torus) =
      ∑ q ∈ Icc 1 X, ∑ a ∈ Icc 1 X, ∑ u ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ v ∈ Icc 1 X,
        if q * (a * u) * (b * v) ≤ X then pairedFreeAtom W scale z H Z α q a b u v else 0 := by
  let F := pairedFreeAtom W scale z H Z α
  let G (q u v : ℕ) := ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, F q a b (u / a) (v / b)
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors, G q u (n / q / u) := by
      rw [finiteTransform_eq_frontier_expSum, expSum]
      refine sum_congr rfl fun n hn ↦ ?_
      have hprime : n.divisors.filter Nat.Prime = n.primeFactors := by
        ext p
        simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, and_comm]
      rw [pairedPrimeBranch_productFreePart (mem_Icc.mp hn).1, ← hprime, sum_filter, sum_mul]
      refine sum_congr rfl fun q hq ↦ ?_
      have hproduct {u : ℕ} (hu : u ∈ (n / q).divisors) : q * u * (n / q / u) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)]
      by_cases hp : q.Prime
      · rw [if_pos hp, sum_mul]
        refine sum_congr rfl fun u hu ↦ ?_
        by_cases hw : Z ≤ q ∧ ∀ g ∈ W, g.Holds n (pairedPrimeLabels n q u)
        · rw [if_pos hw, sum_mul]
          refine sum_congr rfl fun a ha ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun b hb ↦ ?_
          simp only [F, pairedFreeAtom, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb), hproduct hu, hp, hw.1, true_and]
          exact (if_pos hw.2).symm
        · rw [if_neg hw, zero_mul]
          symm
          refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
          simp only [F, pairedFreeAtom, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb), hproduct hu, hp, hw, true_and, if_false]
      · rw [if_neg hp, zero_mul]
        symm
        exact sum_eq_zero fun u _ ↦ sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦
          if_neg (fun h ↦ hp h.1)
    _ = ∑ q ∈ Icc 1 X, ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X,
        if q * u * v ≤ X then G q u v else 0 := sum_factor_triples X G
    _ = _ := sum_congr rfl fun q hq ↦ sum_split_sides X q (mem_Icc.mp hq).1 (F q)

/-- Separate the two prefix lengths from any coefficient on the complete factors.
The coefficient can depend on the endpoint used to freeze the moving walls. -/
theorem finiteTransform_pairedSieve_reindex (X : ℕ) (z H α : ℝ)
    (C : ℕ → ℕ → ℕ → ℂ) :
    finiteTransform X (fun n ↦ ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors,
      C q u (n / q / u) * ((productSieve z H u : ℂ) * (productSieve z H (n / q / u) : ℂ))) (α : Torus) =
      ∑ a ∈ prefixIndices z H X, ∑ b ∈ prefixIndices z H X, ∑ q ∈ Icc 1 X, ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X,
        if q * (a * u) * (b * v) ≤ X then
          C q (a * u) (b * v) * (singlePrefixFactor z H a * singlePrefixFactor z H b) *
            Goldbach.e ((q * (a * u) * (b * v) : ℕ) * α) else 0 := by
  let F (q a b u v : ℕ) := C q (a * u) (b * v) * (singlePrefixFactor z H a * singlePrefixFactor z H b) *
    Goldbach.e ((q * (a * u) * (b * v) : ℕ) * α)
  let G (q u v : ℕ) := ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, F q a b (u / a) (v / b)
  let R (q a b u v : ℕ) := if q * (a * u) * (b * v) ≤ X then F q a b u v else 0
  let s := Icc 1 X
  calc
    _ = ∑ n ∈ s, ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors, G q u (n / q / u) := by
      rw [finiteTransform_eq_frontier_expSum, expSum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun q hq ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun u hu ↦ ?_
      have hn : q * u * (n / q / u) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)]
      simp only [productSieve_eq_sum_prefixFactors, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
      simp only [F, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb), hn]
    _ = ∑ q ∈ s, ∑ u ∈ s, ∑ v ∈ s, if q * u * v ≤ X then G q u v else 0 := sum_factor_triples X G
    _ = ∑ q ∈ s, ∑ a ∈ s, ∑ u ∈ s, ∑ b ∈ s, ∑ v ∈ s, R q a b u v :=
      sum_congr rfl fun q hq ↦ sum_split_sides X q (mem_Icc.mp hq).1 (F q)
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ q ∈ s, ∑ u ∈ s, ∑ v ∈ s, R q a b u v := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      calc
        _ = ∑ q ∈ s, ∑ b ∈ s, ∑ u ∈ s, ∑ v ∈ s, R q a b u v := sum_congr rfl fun _ _ ↦ sum_comm
        _ = _ := sum_comm
    _ = _ := by
      change _ = ∑ a ∈ s.filter (fun k ↦ singlePrefixFactor z H k ≠ 0),
        ∑ b ∈ s.filter (fun k ↦ singlePrefixFactor z H k ≠ 0), _
      rw [sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases ha : singlePrefixFactor z H a = 0
      · simp [R, F, ha]
      · rw [if_pos ha, sum_filter]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hb : singlePrefixFactor z H b = 0
        · simp [R, F, hb]
        · simp only [if_pos hb, s, R, F]

#print axioms pairedFree_reindex
#print axioms finiteTransform_pairedSieve_reindex

end

end GoldbachT12.B1
