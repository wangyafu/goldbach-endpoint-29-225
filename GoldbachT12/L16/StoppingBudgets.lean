import GoldbachT12.L16.PrimeRectangle
import GoldbachT12.LogScale
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Bounds on the dyadic windows and the labels used in stopped rectangles. -/

open scoped BigOperators

namespace GoldbachT12.L16

def dyadicScale (p : ℕ) : ℕ := 2^(Nat.log 2 p)

theorem dyadicScale_bounds {p : ℕ} (hp : 0 < p) : dyadicScale p ≤ p ∧ p < 2*dyadicScale p := by
  refine ⟨Nat.pow_log_le_self _ hp.ne', ?_⟩
  simpa only [dyadicScale, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p

theorem dyadic_rectangle_bounds {X u p : ℕ} {z Z : ℝ} (hu : 0 < u) (hp : 0 < p)
    (hz : z ≤ p) (hZ : (p:ℝ) < Z) (hX : u*p ≤ X) :
    dyadicScale u * dyadicScale p ≤ X ∧ z/2 < (dyadicScale p : ℝ) ∧ (dyadicScale p : ℝ) < Z := by
  have h := dyadicScale_bounds hp
  have hlt : (p:ℝ) < 2 * (dyadicScale p : ℝ) := by exact_mod_cast h.2
  exact ⟨(Nat.mul_le_mul (dyadicScale_bounds hu).1 h.1).trans hX,
    by linarith, (show (dyadicScale p : ℝ) ≤ p by exact_mod_cast h.1).trans_lt hZ⟩

theorem dyadic_rectangle_count (X : ℕ) {I : Finset (ℕ × ℕ)}
    (hI : ∀ d ∈ I, ∃ i j, i ≤ Nat.log 2 X ∧ j ≤ Nat.log 2 X ∧ d = (2^i,2^j)) :
    I.card ≤ (Nat.log 2 X + 1)^2 := by
  classical
  let B := Finset.range (Nat.log 2 X + 1)
  have hs : I ⊆ (B.product B).image (fun d ↦ (2^d.1,2^d.2)) := by
    intro d hd
    obtain ⟨i,j,hi,hj,rfl⟩ := hI d hd
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp [B, pow_two]))

theorem StoppingBlock.longWeight_sq_le {ι : Type*} {M N : ℕ} {z Z A : ℝ}
    (d : StoppingBlock ι M N z Z) (hA : 0 ≤ A) (k b : ℕ)
    (hcount : ∀ u, (d.terms u).card ≤ u.divisors.card^b)
    (hw : ∀ u, ∀ j ∈ d.terms u, ‖d.weight u j‖ ≤ A) :
    ∑ u ∈ Finset.range M, ‖d.rectangle.longWeight k (M+u)‖^2 ≤
      A^2 * (2*(M:ℝ)) * (1+Real.log (2*(M:ℝ)))^(2^(2*b)-1) := by
  have hMp := d.M_pos
  have hpt (u : ℕ) : ‖d.longWeight k u‖ ≤ A * (u.divisors.card : ℝ)^b := by
    refine (d.longWeight_norm_le u k).trans ?_
    exact (Finset.sum_le_sum (hw u)).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((d.terms u).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount u) hA)
  calc
    _ ≤ ∑ u ∈ Finset.range M, A^2 * (((M+u).divisors.card : ℝ)^(2*b)) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simpa only [StoppingBlock.rectangle, mul_pow, ← pow_mul, Nat.mul_comm 2] using
        pow_le_pow_left₀ (norm_nonneg _) (hpt (M+u)) 2
    _ = A^2 * (∑ u ∈ Finset.Ico M (2*M), (u.divisors.card : ℝ)^(2*b)) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show 2*M-M = M by omega]
    _ ≤ _ := by
      have hsub : Finset.Ico M (2*M) ⊆ Finset.Ioc 0 (2*M) := fun u hu ↦
        Finset.mem_Ioc.mpr ⟨hMp.trans_le (Finset.mem_Ico.mp hu).1,(Finset.mem_Ico.mp hu).2.le⟩
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
        (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using divisor_moment (2*b) (2*M) (by omega))

theorem rough_squarefree_divisor_bound {X n : ℕ} {Z t : ℝ} (hX : 0 < X) (hn : n ≤ X)
    (ht : 0 < t) (hZ : (2*(X:ℝ))^t ≤ Z) (hr : Rough Z n) (hs : Squarefree n) :
    n.divisors.card ≤ 2^⌊t⁻¹⌋₊ := by
  let k := n.primeFactors.card
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h2X : 1 < 2*(X:ℝ) := by linarith
  have hpos := (Real.one_lt_rpow h2X ht).le
  have hg : ((2*(X:ℝ))^t)^k ≤ (n : ℝ) := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2*(X:ℝ))^t := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ zero_le_one.trans hpos) (fun p hp ↦ hZ.trans (hr.2 p hp))
      _ = _ := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have hn' : (n:ℝ) ≤ 2*(X:ℝ) := by
    have h : (n:ℝ) ≤ X := by exact_mod_cast hn
    linarith
  have hh := Real.log_le_log (pow_pos (zero_lt_one.trans_le hpos) k) (hg.trans hn')
  rw [Real.log_pow, Real.log_rpow (zero_lt_one.trans h2X)] at hh
  have hlog := Real.log_pos h2X
  have hk : (k:ℝ) ≤ t⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht]
    by_contra! hbad
    nlinarith only [hh, mul_lt_mul_of_pos_right hbad hlog]
  have hd : n.divisors.card = 2^k := by
    rw [Nat.card_divisors hr.1, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have he := (Nat.squarefree_iff_factorization_le_one hr.1).mp hs p
    have hp' := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hr.1 (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [hd]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_floor hk)

#print axioms dyadic_rectangle_bounds
#print axioms dyadic_rectangle_count
#print axioms StoppingBlock.longWeight_sq_le
#print axioms rough_squarefree_divisor_bound

end GoldbachT12.L16
