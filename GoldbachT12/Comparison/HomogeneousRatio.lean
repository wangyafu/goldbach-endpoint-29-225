import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The complete homogeneous polynomial ratio bound used by the T12 archive. -/

open scoped BigOperators
open Finset.Nat

namespace GoldbachT12.T12

def powerMonomial {K : Type*} [CommMonoid K] {k : ℕ} (u : Fin k → K) (e : Fin k → ℕ) : K :=
  ∏ i, (u i)^e i

def completeHomogeneous {K : Type*} [CommSemiring K] {k : ℕ} (u : Fin k → K) (n : ℕ) : K :=
  ∑ e ∈ antidiagonalTuple k n, powerMonomial u e

noncomputable section

theorem completeHomogeneous_nonneg {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    0 ≤ completeHomogeneous u n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu i) _

private theorem update_total {k : ℕ} (e : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    (∑ j, Function.update e i a j) + e i = (∑ j, e j) + a := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)]
  omega

private theorem powerMonomial_succ_at {k : ℕ} (u : Fin k → ℝ) (e : Fin k → ℕ) (i : Fin k) :
    powerMonomial u (Function.update e i (e i+1)) = u i * powerMonomial u e := by
  let f (j : Fin k) := (u j)^e j
  have hfun (j : Fin k) : (u j)^(Function.update e i (e i+1) j) =
      Function.update f i ((u i)^(e i+1)) j := by
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj,f]
  unfold powerMonomial
  simp_rw [hfun]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i), pow_succ]
  change f i*u i* (∏ j ∈ Finset.univ.erase i, f j) = _
  ring

private theorem completeHomogeneous_coordinate_step {k : ℕ} (u : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    (∑ e ∈ antidiagonalTuple k (n+1), (e i:ℝ)*powerMonomial u e) =
      ∑ e ∈ antidiagonalTuple k n, ((e i:ℝ)+1)*(u i*powerMonomial u e) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonalTuple k (n+1)) (fun e ↦ 0 < e i)]
  have hzero : (∑ e ∈ (antidiagonalTuple k (n+1)).filter (fun e ↦ ¬0 < e i), (e i:ℝ)*powerMonomial u e) = 0 := by
    refine Finset.sum_eq_zero (fun e he ↦ ?_)
    have hz : e i = 0 := by have hn := (Finset.mem_filter.mp he).2; omega
    simp only [hz,Nat.cast_zero,zero_mul]
  rw [hzero,add_zero]
  symm
  let up (e : Fin k → ℕ) := Function.update e i (e i+1)
  let down (e : Fin k → ℕ) := Function.update e i (e i-1)
  refine Finset.sum_nbij' up down ?_ ?_ ?_ ?_ ?_
  · intro e he
    refine Finset.mem_filter.mpr ⟨mem_antidiagonalTuple.mpr ?_,by simp [up]⟩
    have h := update_total e i (e i+1)
    have hsum := mem_antidiagonalTuple.mp he
    dsimp only [up]
    omega
  · intro e he
    obtain ⟨he,hpos⟩ := Finset.mem_filter.mp he
    have h := update_total e i (e i-1)
    have hsum := mem_antidiagonalTuple.mp he
    apply mem_antidiagonalTuple.mpr
    dsimp only [down]
    omega
  · intro e _
    funext j
    by_cases hj : j = i
    · subst j; simp [up,down]
    · simp [up,down,Function.update_of_ne hj]
  · intro e he
    have hpos := (Finset.mem_filter.mp he).2
    funext j
    by_cases hj : j = i
    · subst j
      simp only [up,down,Function.update_self]
      omega
    · simp [up,down,Function.update_of_ne hj]
  · intro _ _
    simp only [up,Function.update_self,powerMonomial_succ_at,Nat.cast_add,Nat.cast_one]

theorem completeHomogeneous_ratio {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) {R : ℝ}
    (hR : ∀ i, u i ≤ R) (n : ℕ) :
    completeHomogeneous u (n+1) ≤ (((n+k:ℕ):ℝ)/((n+1:ℕ):ℝ))*R*completeHomogeneous u n := by
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hsum : ((n+1:ℕ):ℝ)*completeHomogeneous u (n+1) ≤
      ((n+k:ℕ):ℝ)*R*completeHomogeneous u n := by
    unfold completeHomogeneous
    rw [Finset.mul_sum]
    calc
      _ = ∑ e ∈ antidiagonalTuple k (n+1), (∑ i, (e i:ℝ))*powerMonomial u e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← Nat.cast_sum,mem_antidiagonalTuple.mp he]
      _ = ∑ i, ∑ e ∈ antidiagonalTuple k (n+1), (e i:ℝ)*powerMonomial u e := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = ∑ e ∈ antidiagonalTuple k n, ∑ i, ((e i:ℝ)+1)*(u i*powerMonomial u e) := by
        simp only [completeHomogeneous_coordinate_step]
        rw [Finset.sum_comm]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hm : 0 ≤ powerMonomial u e := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu i) _
        calc
          _ ≤ ∑ i, ((e i:ℝ)+1)*(R*powerMonomial u e) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hR i) hm) (by positivity)
          _ = _ := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Nat.cast_sum, mem_antidiagonalTuple.mp he]
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add]
            ring
  calc
    _ ≤ (((n+k:ℕ):ℝ)*R*completeHomogeneous u n)/((n+1:ℕ):ℝ) :=
      (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hsum)
    _ = _ := by ring

#print axioms completeHomogeneous_ratio

end
end GoldbachT12.T12
