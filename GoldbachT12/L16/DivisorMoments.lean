import GoldbachT12.L16.PrimeMoments
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-! Uniform divisor moments from the powers of the Dirichlet convolution unit weight. -/

open scoped BigOperators ArithmeticFunction.zeta

namespace GoldbachT12.L16

theorem divisorCount_mul_le (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_surjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_
  intro d hd
  have hmem := Nat.mem_divisors.mp hd
  obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hmem.1
  have hne := mul_ne_zero_iff.mp hmem.2
  exact ⟨(u,v), Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hu,hne.1⟩, Nat.mem_divisors.mpr ⟨hv,hne.2⟩⟩, huv.symm⟩

theorem divisorPower_le_convolution (B : ℕ) {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card^B ≤ (ζ ^ (2^B)) n := by
  induction B generalizing n with
  | zero => simp [ArithmeticFunction.zeta_apply_ne hn]
  | succ B ih =>
    rw [show (2:ℕ)^(B+1) = 2^B + 2^B by rw [pow_succ]; omega, pow_add ζ (2^B) (2^B),
      ArithmeticFunction.mul_apply]
    calc
      n.divisors.card^(B+1) = ∑ _p ∈ n.divisorsAntidiagonal, n.divisors.card^B := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ ↦ n.divisors.card^B), Finset.sum_const,
          nsmul_eq_mul, pow_succ, mul_comm]
        rfl
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        calc
          _ ≤ (p.1.divisors.card * p.2.divisors.card)^B :=
            Nat.pow_le_pow_left (he ▸ divisorCount_mul_le p.1 p.2) _
          _ ≤ _ := by
            rw [mul_pow]
            exact Nat.mul_le_mul (ih (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp))
              (ih (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp))

theorem sum_over_divisors {α : Type*} [AddCommMonoid α] (X : ℕ) (f : ℕ → α) :
    (∑ n ∈ Finset.Ioc 0 X, ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Finset.Ioc 0 X, ∑ m ∈ Finset.Ioc 0 (X/d), f m := by
  rw [Finset.sum_sigma' (Finset.Ioc 0 X) Nat.divisors (fun _ d ↦ f d),
    Finset.sum_sigma' (Finset.Ioc 0 X) (fun d ↦ Finset.Ioc 0 (X/d)) (fun _ m ↦ f m)]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 / p.2, p.2⟩) (fun p _ ↦ ⟨p.1 * p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hnpos, hnle⟩ := Finset.mem_Ioc.mp hn
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hnpos
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos, (Nat.div_le_self _ _).trans hnle⟩,
      Finset.mem_Ioc.mpr ⟨hdpos, (Nat.le_div_iff_mul_le (Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos)).2 ?_⟩⟩
    simpa [Nat.mul_comm p.2, Nat.div_mul_cancel hdvd] using hnle
  · intro p hp
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hp
    have hdpos := (Finset.mem_Ioc.mp hd).1
    have hmpos := (Finset.mem_Ioc.mp hm).1
    have hprod := Nat.mul_pos hdpos hmpos
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hprod, ?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hprod.ne'⟩⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hdpos).1 (Finset.mem_Ioc.mp hm).2
  · intro p hp
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1]
  · intro p hp
    rw [Nat.mul_div_cancel _ (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hp).2).1]
  · intros
    rfl

theorem convolution_sum_le (B X : ℕ) (hX : 0 < X) :
    ∑ n ∈ Finset.Ioc 0 X, ((ζ^(B+1)) n : ℝ) ≤ (X : ℝ) * (1 + Real.log X)^B := by
  induction B generalizing X with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, mul_one]
    calc
      _ = ∑ _n ∈ Finset.Ioc 0 X, (1:ℝ) := Finset.sum_congr rfl fun n hn ↦ by
        rw [ArithmeticFunction.zeta_apply_ne (Finset.mem_Ioc.mp hn).1.ne', Nat.cast_one]
      _ = (X : ℝ) := by simp
      _ ≤ _ := le_rfl
  | succ B ih =>
    simp_rw [pow_succ ζ (B+1), ArithmeticFunction.mul_zeta_apply, Nat.cast_sum]
    rw [sum_over_divisors]
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 X, ((X : ℝ) / d) * (1 + Real.log X)^B := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hdpos := (Finset.mem_Ioc.mp hd).1
        have hdle := (Finset.mem_Ioc.mp hd).2
        have hdiv := Nat.div_pos hdle hdpos
        have hdp : (0 : ℝ) < d := by exact_mod_cast hdpos
        have hdiv' : (0 : ℝ) < (X / d : ℕ) := by exact_mod_cast hdiv
        have hlog' := Real.log_nonneg (show 1 ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast hdiv)
        have hlogbase : 0 ≤ 1 + Real.log ((X / d : ℕ) : ℝ) := by linarith
        refine (ih (X/d) hdiv).trans (mul_le_mul ?_ ?_ (pow_nonneg hlogbase _) (by positivity))
        · exact (le_div_iff₀ hdp).2 (by exact_mod_cast Nat.div_mul_le_self X d)
        · exact pow_le_pow_left₀ hlogbase (add_le_add_right
            (Real.log_le_log hdiv' (show ((X / d : ℕ) : ℝ) ≤ X by exact_mod_cast Nat.div_le_self X d)) 1) _
      _ = ((X : ℝ) * (1 + Real.log X)^B) * (harmonic X : ℝ) := by
        rw [← harmonic_eq_sum_Ioc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (by positivity)

theorem divisor_moment (B X : ℕ) (hX : 0 < X) :
    ∑ n ∈ Finset.Ioc 0 X, (n.divisors.card : ℝ)^B ≤ (X : ℝ) * (1 + Real.log X)^(2^B-1) := by
  have hp : (2 : ℕ)^B - 1 + 1 = 2^B := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, ((ζ^(2^B)) n : ℝ) :=
      Finset.sum_le_sum (fun n hn ↦ by exact_mod_cast divisorPower_le_convolution B (Finset.mem_Ioc.mp hn).1.ne')
    _ ≤ _ := by simpa only [hp] using convolution_sum_le (2^B-1) X hX

#print axioms divisorPower_le_convolution
#print axioms divisor_moment

end GoldbachT12.L16
