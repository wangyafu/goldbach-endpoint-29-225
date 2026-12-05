import GoldbachB1.SingleFreePrefix
import GoldbachB1.SingleCofactorInterval
import GoldbachB1.ContinuousTypeI
import GoldbachB1.StepVarianceTransfer

/-! An exact ordinary Type I polynomial for the L22 free part of one single column. -/

open Finset Goldbach
open scoped Classical

namespace GoldbachT12.B1

open L15 L16 L22

noncomputable section

private theorem sum_multipliers {R : Type*} [AddCommMonoid R] (X : ℕ) (F : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 X, ∑ m ∈ n.divisors, F m (n / m)) =
      ∑ m ∈ Icc 1 (Y X), ∑ j ∈ Ioc 0 (X / m), F m j := by
  rw [sum_sigma' (Icc 1 X), sum_sigma' (Icc 1 (Y X))]
  refine sum_bij' (fun v _ ↦ ⟨v.2, v.1 / v.2⟩) (fun v _ ↦ ⟨v.2 * v.1, v.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hv
    obtain ⟨hn, hm⟩ := mem_sigma.mp hv
    obtain ⟨hn₀, hnX⟩ := mem_Icc.mp hn
    have hmn := Nat.dvd_of_mem_divisors hm
    have hm₀ := Nat.pos_of_dvd_of_pos hmn hn₀
    have hmX := (Nat.le_of_dvd hn₀ hmn).trans hnX
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm₀, hmX.trans ?_⟩, mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hmn) hm₀, Nat.div_le_div_right hnX⟩⟩
    unfold Y
    omega
  · rintro ⟨m, j⟩ hv
    obtain ⟨hm, hj⟩ := mem_sigma.mp hv
    have hm₀ := (mem_Icc.mp hm).1
    obtain ⟨hj₀, hjX⟩ := mem_Ioc.mp hj
    have hn₀ := Nat.mul_pos hj₀ hm₀
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hn₀, (Nat.le_div_iff_mul_le hm₀).mp hjX⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hn₀.ne'⟩⟩
  · exact fun _ hv ↦ by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2)]
  · exact fun _ hv ↦ by rw [Nat.mul_div_cancel _ (mem_Icc.mp (mem_sigma.mp hv).1).1]
  · exact fun _ _ ↦ rfl

def singleFreePieces (u : ℝ) (X m : ℕ) : Finset ℕ :=
  if (m : ℝ) ≤ x X ^ u then m.divisors else ∅

def singleFreeEndpoints {k : ℕ} (W : Finset (BranchLogForm (k + 1))) (X m d : ℕ) : ℕ × ℕ :=
  if h : 0 < m ∧ d ∣ m ∧ d.primeFactorsList.length = k then
    let I := singleCofactor_interval (X := X) h.1 h.2.1 h.2.2 W
    (I.choose, I.choose_spec.choose)
  else (0, 0)

theorem singleFreeEndpoints_spec {k X m d : ℕ} (W : Finset (BranchLogForm (k + 1)))
    (hm : 0 < m) (hd : d ∣ m) (hk : d.primeFactorsList.length = k) {j : ℕ} (hj : j ∈ Icc 1 X) :
    (∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) ↔
      (singleFreeEndpoints W X m d).1 < j ∧ j ≤ (singleFreeEndpoints W X m d).2 := by
  have h : 0 < m ∧ d ∣ m ∧ d.primeFactorsList.length = k := ⟨hm, hd, hk⟩
  simp only [singleFreeEndpoints, dif_pos h]
  exact (singleCofactor_interval hm hd hk W).choose_spec.choose_spec.2 j hj

theorem singleFree_typeIWindowSum {k X Z : ℕ} (W : Finset (BranchLogForm (k + 1)))
    (scale : ℂ) (u z H α : ℝ)
    (hsupp : ∀ m ∈ Icc 1 (Y X), ∀ j ∈ Ioc 0 (X / m), ∀ d ∈ m.divisors,
      singleFreeWeight (k := k) z H Z scale m d ≠ 0 →
      (∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) → (m : ℝ) ≤ x X ^ u) :
    finiteTransform X (productFreePart (singlePrimeBranch W scale) z H Z) (α : Torus) =
      typeIWindowSum (singleFreePieces u) (fun X m d ↦ (singleFreeEndpoints W X m d).1)
        (fun X m d ↦ (singleFreeEndpoints W X m d).2) (fun _ m d ↦ singleFreeWeight (k := k) z H Z scale m d) X α := by
  rw [finiteTransform_eq_frontier_expSum, expSum]
  let F (m j : ℕ) := (∑ d ∈ m.divisors,
      if ∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d) then
        singleFreeWeight (k := k) z H Z scale m d else 0) * e ((m : ℝ) * j * α)
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ m ∈ n.divisors, F m (n / m) := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [singlePrimeBranch_productFreePart (mem_Icc.mp hn).1, sum_mul]
      refine sum_congr rfl fun m hm ↦ ?_
      have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm)
      have hphase : e ((n : ℝ) * α) = e ((m : ℝ) * (n / m : ℕ) * α) := by
        have hh : (((n / m) * m : ℕ) : ℝ) = n := by exact_mod_cast he
        rw [← hh, Nat.cast_mul, mul_comm ((n / m : ℕ) : ℝ)]
      simp only [F, he, hphase]
    _ = ∑ m ∈ Icc 1 (Y X), ∑ j ∈ Ioc 0 (X / m), F m j := sum_multipliers X F
    _ = _ := by
      unfold typeIWindowSum
      refine sum_congr rfl fun m hm ↦ ?_
      have hm₀ := (mem_Icc.mp hm).1
      by_cases hM : (m : ℝ) ≤ x X ^ u
      · simp only [singleFreePieces, hM, if_true, F, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun d hd ↦ ?_
        let weight := singleFreeWeight (k := k) z H Z scale m d
        by_cases hw : weight = 0
        · have hw' : singleFreeWeight (k := k) z H Z scale m d = 0 := hw
          simp [hw']
        · have hk : d.primeFactorsList.length = k := by
            by_contra! hdeg
            exact hw (if_neg hdeg)
          have he : ((Ioc 0 (X / m)).filter fun j ↦ ∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) =
              Ioc (singleFreeEndpoints W X m d).1 (min (singleFreeEndpoints W X m d).2 (X / m)) := by
            ext j
            simp only [mem_filter, mem_Ioc, le_min_iff]
            constructor
            · rintro ⟨⟨hj, hcap⟩, hwin⟩
              have hj' : j ∈ Icc 1 X := mem_Icc.mpr ⟨hj, hcap.trans (Nat.div_le_self _ _)⟩
              obtain ⟨hlo, hhi⟩ := (singleFreeEndpoints_spec W hm₀ (Nat.dvd_of_mem_divisors hd) hk hj').mp hwin
              exact ⟨hlo, hhi, hcap⟩
            · rintro ⟨hlo, hhi, hcap⟩
              have hj : 0 < j := (Nat.zero_le _).trans_lt hlo
              have hj' : j ∈ Icc 1 X := mem_Icc.mpr ⟨hj, hcap.trans (Nat.div_le_self _ _)⟩
              exact ⟨⟨hj, hcap⟩, (singleFreeEndpoints_spec W hm₀ (Nat.dvd_of_mem_divisors hd) hk hj').mpr ⟨hlo, hhi⟩⟩
          simp only [ite_mul, zero_mul, ← sum_filter, he, mul_sum]
      · simp only [singleFreePieces, hM, if_false, sum_empty]
        refine sum_eq_zero fun j hj ↦ ?_
        have hz : ∀ d ∈ m.divisors,
            (if ∀ g ∈ W, g.Holds (j * m) (singlePrimeLabels k (j * m) d)
              then singleFreeWeight (k := k) z H Z scale m d else 0) = 0 := by
          intro d hd
          split_ifs with h
          · by_contra hw
            exact hM (hsupp m hm j hj d hd hw h)
          · rfl
        simp [F, sum_eq_zero hz]

#print axioms singleFree_typeIWindowSum

end

end GoldbachT12.B1
