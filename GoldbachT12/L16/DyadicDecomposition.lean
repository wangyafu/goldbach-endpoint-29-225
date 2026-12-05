import GoldbachT12.L16.StoppingBudgets
import GoldbachT12.L16.LabelledStopping

/-! Exact dyadic partition of the reindexed stopped sum. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

def dyadicWindows (X : ℕ) (z Z : ℝ) : Finset (ℕ × ℕ) :=
  let I := Finset.range (Nat.log 2 X + 1)
  (I.product I).filter (fun k ↦ 2^k.1 * 2^k.2 ≤ X ∧ z/2 < ((2:ℕ)^k.2 : ℝ) ∧ ((2:ℕ)^k.2 : ℝ) < Z)

theorem dyadicWindows_card_le (X : ℕ) (z Z : ℝ) :
    (dyadicWindows X z Z).card ≤ (Nat.log 2 X + 1)^2 := by
  unfold dyadicWindows
  exact (Finset.card_filter_le _ _).trans_eq (by simp [pow_two])

theorem dyadicWindows_scales {X : ℕ} {z Z : ℝ} {k : ℕ × ℕ} (hk : k ∈ dyadicWindows X z Z) :
    2^k.1 * 2^k.2 ≤ X ∧ z/2 < ((2:ℕ)^k.2 : ℝ) ∧ ((2:ℕ)^k.2 : ℝ) < Z :=
  (Finset.mem_filter.mp hk).2

private theorem dyadicScale_eq_pow {p j : ℕ} (h : p ∈ Finset.Ico (2^j) (2*(2^j))) : Nat.log 2 p = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp h).1
    (by simpa only [pow_succ'] using (Finset.mem_Ico.mp h).2)

theorem sum_dyadic_windows {β : Type*} [AddCommMonoid β] (X : ℕ) (z Z : ℝ) (f : ℕ → ℕ → β) :
    (∑ p ∈ eligiblePrimes X z Z, ∑ u ∈ Finset.Ioc 0 (X/p), f u p) =
      ∑ k ∈ dyadicWindows X z Z, ∑ u ∈ Finset.Ico (2^k.1) (2*(2^k.1)),
        ∑ p ∈ StoppingBlock.primes (2^k.2) z Z, if u*p ≤ X then f u p else 0 := by
  classical
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma' (eligiblePrimes X z Z) (fun p ↦ Finset.Ioc 0 (X/p)) (fun p u ↦ f u p)]
  simp_rw [Finset.sum_sigma' (Finset.Ico _ _) (fun u ↦ (StoppingBlock.primes _ z Z).filter (fun p ↦ u*p ≤ X)) (fun u p ↦ f u p)]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun w _ ↦ ⟨(Nat.log 2 w.2,Nat.log 2 w.1), ⟨w.2,w.1⟩⟩)
    (fun w _ ↦ ⟨w.2.2,w.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hp, hu⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hp, hprime, hz, hZ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp0,hpX⟩ := Finset.mem_Ioc.mp hp
    obtain ⟨hu0,huX⟩ := Finset.mem_Ioc.mp hu
    have hup := (Nat.le_div_iff_mul_le hp0).1 huX
    have huX' := huX.trans (Nat.div_le_self X w.1)
    have hscales := dyadic_rectangle_bounds hu0 hp0 hz hZ hup
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩, ?_⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr (dyadicScale_bounds hu0),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (dyadicScale_bounds hp0),hprime,hz,hZ⟩,hup⟩⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (b := 2) huX'))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (b := 2) hpX))
    · simpa only [dyadicScale, Nat.cast_pow] using hscales
  · intro w hw
    obtain ⟨_,hw⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hu,hp⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hp, hup⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hpp,hzp,hpZ⟩ := Finset.mem_filter.mp hp
    have hu0 : 0 < w.2.1 := (Nat.pow_pos (by decide)).trans_le (Finset.mem_Ico.mp hu).1
    have hpX : w.2.2 ≤ X := (Nat.le_mul_of_pos_left _ hu0).trans hup
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpp.pos,hpX⟩,hpp,hzp,hpZ⟩,
      Finset.mem_Ioc.mpr ⟨hu0,(Nat.le_div_iff_mul_le hpp.pos).2 hup⟩⟩
  · intro ⟨p,u⟩ _
    rfl
  · intro ⟨⟨i,j⟩,⟨u,p⟩⟩ hw
    obtain ⟨_, hw⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hu, hp⟩ := Finset.mem_sigma.mp hw
    have hi := dyadicScale_eq_pow hu
    have hj := dyadicScale_eq_pow (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    simp [hi,hj]
  · intros
    rfl

#print axioms dyadicWindows_card_le
#print axioms dyadicWindows_scales
#print axioms sum_dyadic_windows

end
end GoldbachT12.L16
