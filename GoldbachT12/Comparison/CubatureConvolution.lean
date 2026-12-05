import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Integer convolution computes cubature numerator moments without visiting every node. -/

open scoped BigOperators
open Finset.Nat

namespace GoldbachT12.T12

def oddPowerCoefficients : (k : ℕ) → (Fin k → ℕ) → ℕ → List ℕ
  | 0, _, m => (List.range (m+1)).map (fun r ↦ if r = 0 then 1 else 0)
  | k+1, a, m =>
      let tail := oddPowerCoefficients k (Fin.tail a) m
      (List.range (m+1)).map (fun r ↦
        ((List.Nat.antidiagonal r).map (fun p ↦ (2*p.1+1)^a 0 * (tail[p.2]?.getD 0))).sum)

private theorem list_sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x ↦ ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem list_sum_mul_left {α : Type*} (l : List α) (f : α → ℕ) (a : ℕ) :
    (l.map (fun x ↦ a*f x)).sum = a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

theorem oddPowerCoefficients_eq (k : ℕ) (a : Fin k → ℕ) {m r : ℕ} (hr : r ≤ m) :
    (oddPowerCoefficients k a m)[r]?.getD 0 = ∑ b ∈ antidiagonalTuple k r, ∏ i, (2*b i+1)^a i := by
  induction k generalizing r with
  | zero =>
    have hr' : r < m+1 := Nat.lt_succ_of_le hr
    rw [oddPowerCoefficients,List.getElem?_map,List.getElem?_range hr']
    cases r <;> simp
  | succ k ih =>
    have hr' : r < m+1 := Nat.lt_succ_of_le hr
    rw [oddPowerCoefficients,List.getElem?_map,List.getElem?_range hr']
    change ((List.Nat.antidiagonal r).map (fun p ↦ (2*p.1+1)^a 0*(oddPowerCoefficients k (Fin.tail a) m)[p.2]?.getD 0)).sum =
      ((List.Nat.antidiagonalTuple (k+1) r).map (fun b ↦ ∏ i, (2*b i+1)^a i)).sum
    rw [List.Nat.antidiagonalTuple,list_sum_flatMap_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hp' := List.Nat.mem_antidiagonal.mp hp
    have hpr : p.2 ≤ m := by omega
    rw [ih (Fin.tail a) hpr]
    rw [List.map_map]
    have he : (fun b ↦ ∏ i, (2*b i+1)^a i) ∘ Fin.cons p.1 =
        fun b : Fin k → ℕ ↦ (2*p.1+1)^a 0 * ∏ i, (2*b i+1)^a i.succ := by
      funext b
      simp only [Function.comp_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [he,list_sum_mul_left]
    rfl

#print axioms oddPowerCoefficients_eq

end GoldbachT12.T12
