import GoldbachT12.L16.Stopping
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Reindexing a stopped labelled factorization by the output with its stopped prime removed. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

def factorLabels (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d ↦ n.divisors)).filter (fun v ↦ (∏ j, v j) = n)

theorem mem_factorLabels {d n : ℕ} {v : Fin d → ℕ} :
    v ∈ factorLabels d n ↔ ((∏ j, v j) = n ∧ (n ≠ 0 ∨ d = 0)) := by
  rw [factorLabels, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hd, he⟩
    refine ⟨he, (Nat.eq_zero_or_pos d).elim Or.inr (fun h ↦ Or.inl ?_)⟩
    exact (Nat.mem_divisors.mp (hd ⟨0,h⟩)).2
  · rintro ⟨he,hn|rfl⟩
    · exact ⟨fun j ↦ Nat.mem_divisors.mpr ⟨he ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j),hn⟩,he⟩
    · exact ⟨fun j ↦ j.elim0,he⟩

theorem factorLabels_card_le (d n : ℕ) : (factorLabels d n).card ≤ n.divisors.card^d :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_piFinset_const _ _)

theorem factorLabels_dvd {d n : ℕ} {v : Fin d → ℕ} (hv : v ∈ factorLabels d n) (i : Fin d) : v i ∣ n := by
  exact (mem_factorLabels.mp hv).1 ▸ Finset.dvd_prod_of_mem v (Finset.mem_univ i)

def restoreFactor {d : ℕ} (i : Fin d) (p : ℕ) (v : Fin d → ℕ) : Fin d → ℕ :=
  Function.update v i (p * v i)

private theorem prod_update_mul {d : ℕ} (i : Fin d) (p : ℕ) (v : Fin d → ℕ) :
    (∏ j, restoreFactor i p v j) = p * ∏ j, v j := by
  rw [restoreFactor, Finset.prod_update_of_mem (Finset.mem_univ i), mul_assoc]
  congr 1
  rw [← Finset.erase_eq, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem prod_update_div {d : ℕ} (i : Fin d) (p : ℕ) (v : Fin d → ℕ) (h : p ∣ v i) :
    p * (∏ j, Function.update v i (v i/p) j) = ∏ j, v j := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← mul_assoc, Nat.mul_div_cancel' h,
    ← Finset.erase_eq, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

theorem reindex_labelled_stop {d n p : ℕ} (i : Fin d) (hn : 0 < n) (hp : 0 < p) (hd : p ∣ n)
    {β : Type*} [AddCommMonoid β] (f : (Fin d → ℕ) → β) :
    (∑ v ∈ (factorLabels d n).filter (fun v ↦ p ∣ v i), f v) =
      ∑ w ∈ factorLabels d (n/p), f (restoreFactor i p w) := by
  classical
  refine Finset.sum_bij' (fun v _ ↦ Function.update v i (v i/p)) (fun w _ ↦ restoreFactor i p w) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hdiv⟩ := Finset.mem_filter.mp hv
    refine mem_factorLabels.mpr ⟨?_, Or.inl (Nat.div_pos (Nat.le_of_dvd hn hd) hp).ne'⟩
    have he := (prod_update_div i p v hdiv).trans (mem_factorLabels.mp hv).1
    exact Nat.eq_of_mul_eq_mul_left hp (he.trans (Nat.mul_div_cancel' hd).symm)
  · intro w hw
    refine Finset.mem_filter.mpr ⟨mem_factorLabels.mpr ⟨?_,Or.inl hn.ne'⟩, ?_⟩
    · rw [prod_update_mul, (mem_factorLabels.mp hw).1, Nat.mul_div_cancel' hd]
    · simp [restoreFactor]
  · intro v hv
    have hdiv := (Finset.mem_filter.mp hv).2
    ext j
    by_cases h : j = i
    · subst j; simp [restoreFactor, Nat.mul_div_cancel' hdiv]
    · simp [restoreFactor, Function.update_of_ne h]
  · intro w _
    ext j
    by_cases h : j = i
    · subst j; simp [restoreFactor, Nat.mul_div_cancel_left _ hp]
    · simp [restoreFactor, Function.update_of_ne h]
  · intro v hv
    congr 1
    have hdiv := (Finset.mem_filter.mp hv).2
    ext j
    by_cases h : j = i
    · subst j; simp [restoreFactor, Nat.mul_div_cancel' hdiv]
    · simp [restoreFactor, Function.update_of_ne h]

def eligiblePrimes (X : ℕ) (z Z : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 X).filter (fun p : ℕ ↦ Nat.Prime p ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z)

theorem reindex_stopped_sum {d X : ℕ} (z Z : ℝ) (i : Fin d)
    {β : Type*} [AddCommMonoid β] (f : ℕ → (Fin d → ℕ) → ℕ → β) :
    (∑ n ∈ Finset.Ioc 0 X, ∑ v ∈ factorLabels d n,
      ∑ p ∈ (v i).primeFactors.filter (fun p : ℕ ↦ z ≤ (p:ℝ) ∧ (p:ℝ) < Z), f n v p) =
    ∑ p ∈ eligiblePrimes X z Z, ∑ u ∈ Finset.Ioc 0 (X/p), ∑ w ∈ factorLabels d u,
      f (p*u) (restoreFactor i p w) p := by
  classical
  have hprime (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) (v : Fin d → ℕ) (hv : v ∈ factorLabels d n) :
      (v i).primeFactors.filter (fun p : ℕ ↦ z ≤ (p:ℝ) ∧ (p:ℝ) < Z) =
        (eligiblePrimes X z Z).filter (fun p ↦ p ∣ v i) := by
    have hn' := Finset.mem_Ioc.mp hn
    have hvi := factorLabels_dvd hv i
    have hne : v i ≠ 0 := fun h ↦ hn'.1.ne' (zero_dvd_iff.mp (h ▸ hvi))
    ext p
    simp only [eligiblePrimes, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpp,hpd,_⟩,hr⟩
      exact ⟨⟨⟨hpp.pos,(Nat.le_of_dvd hn'.1 (hpd.trans hvi)).trans hn'.2⟩,hpp,hr⟩,hpd⟩
    · rintro ⟨⟨_,hpp,hr⟩,hpd⟩
      exact ⟨⟨hpp,hpd,hne⟩,hr⟩
  calc
    _ = ∑ n ∈ Finset.Ioc 0 X, ∑ p ∈ eligiblePrimes X z Z,
          ∑ v ∈ (factorLabels d n).filter (fun v ↦ p ∣ v i), f n v p := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      calc
        _ = ∑ v ∈ factorLabels d n, ∑ p ∈ eligiblePrimes X z Z,
            if p ∣ v i then f n v p else 0 :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hprime n hn v hv, Finset.sum_filter]
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hh (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) :
          (∑ v ∈ (factorLabels d n).filter (fun v ↦ p ∣ v i), f n v p) =
            if p ∣ n then ∑ w ∈ factorLabels d (n/p), f n (restoreFactor i p w) p else 0 := by
        by_cases hd : p ∣ n
        · rw [if_pos hd]
          exact reindex_labelled_stop i (Finset.mem_Ioc.mp hn).1 hp' hd (fun v ↦ f n v p)
        · rw [if_neg hd, Finset.filter_eq_empty_iff.mpr (fun v hv h ↦ hd (h.trans (factorLabels_dvd hv i))),
            Finset.sum_empty]
      rw [Finset.sum_congr rfl hh, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun n _ ↦ n/p) (fun u _ ↦ p*u) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn₀,hnX⟩ := Finset.mem_Ioc.mp hn
        refine Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hd) hp', ?_⟩
        exact Nat.div_le_div_right hnX
      · intro u hu
        obtain ⟨hu₀,huX⟩ := Finset.mem_Ioc.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp' hu₀, ?_⟩,dvd_mul_right _ _⟩
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp').1 huX
      · exact fun n hn ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · exact fun u _ ↦ Nat.mul_div_cancel_left u hp'
      · intro n hn
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

#print axioms factorLabels_card_le
#print axioms reindex_labelled_stop
#print axioms reindex_stopped_sum

end
end GoldbachT12.L16
