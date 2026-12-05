import GoldbachT12.Interfaces
import Mathlib.Algebra.BigOperators.Module

/-! The passage from uniform prefix estimates to the bounded-variation Droll profile. -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace GoldbachT12.B1

theorem unitModel_divisor_expansion {d n : ℕ} (hd : 0 < d) :
    unitModel d n = ((d:ℝ)/d.totient) *
      ∑ e ∈ d.divisors, if e ∣ n then moebiusReal e else 0 := by
  have hset : d.divisors.filter (fun e ↦ e ∣ n) = (d.gcd n).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hed, _⟩, hen⟩
      exact ⟨⟨hed, hen⟩, (Nat.gcd_pos_of_pos_left n hd).ne'⟩
    · rintro ⟨⟨hed, hen⟩, _⟩
      exact ⟨⟨hed, hd.ne'⟩, hen⟩
  have hs : (∑ e ∈ (d.gcd n).divisors, μ e) = if d.Coprime n then (1:ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius]
    simp [ArithmeticFunction.one_apply, Nat.coprime_iff_gcd_eq_one]
  rw [← sum_filter, hset]
  unfold moebiusReal unitModel
  rw [← Int.cast_sum, hs]
  by_cases hc : d.Coprime n
  · rw [if_pos hc.symm, if_pos hc, Int.cast_one, mul_one]
  · have hn : ¬ n.Coprime d := fun h ↦ hc h.symm
    rw [if_neg hn, if_neg hc, Int.cast_zero, mul_zero]

theorem modelFourier_mul_profile_bound (N : ℕ) (ρ f : ℕ → ℝ) (α : Torus)
    {B : ℝ} (hN : 1 ≤ N) (hprefix : ∀ n ∈ Icc 1 N, ‖modelFourier n f α‖ ≤ B) :
    ‖modelFourier N (fun n ↦ ρ n*f n) α‖ ≤ profileBV N ρ * B := by
  let g (j : ℕ) : ℂ := if j = 0 then 0 else (f j : ℂ) * phase j α
  have hg0 : g 0 = 0 := by simp [g]
  have hpart (n : ℕ) : ∑ j ∈ range (n+1), g j = modelFourier n f α := by
    have he : (range (n+1)).erase 0 = Icc 1 n := by
      ext j
      simp only [mem_erase, mem_range, mem_Icc]
      omega
    rw [← sum_erase_add _ g (show 0 ∈ range (n+1) by simp), he, hg0, add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [g, if_neg (Nat.ne_of_gt (mem_Icc.mp hj).1)]
  have hindices : Ico 1 (N+1) = Icc 1 N := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  have he := sum_Ico_by_parts (m := 1) (n := N+1) ρ g (by omega)
  simp only [hindices, Nat.add_sub_cancel, range_one, sum_singleton, hg0, smul_zero, sub_zero, hpart] at he
  have hEq : modelFourier N (fun n ↦ ρ n*f n) α =
      ρ N • modelFourier N f α - ∑ j ∈ Ico 1 N, (ρ (j+1)-ρ j) • modelFourier j f α := by
    rw [← he]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [g, if_neg (Nat.ne_of_gt (mem_Icc.mp hj).1), Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [hEq, profileBV, add_mul, sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hprefix N (mem_Icc.mpr ⟨hN, le_rfl⟩)) (abs_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hj' := mem_Ico.mp hj
    exact mul_le_mul_of_nonneg_left (hprefix j (mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩)) (abs_nonneg _)

#print axioms unitModel_divisor_expansion
#print axioms modelFourier_mul_profile_bound

end GoldbachT12.B1
