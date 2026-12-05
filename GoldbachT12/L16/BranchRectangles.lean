import GoldbachT12.L16.Branch
import GoldbachT12.L16.DyadicDecomposition

/-! Actual L15 rectangles for the stopped terms of an affine branch. -/

open scoped BigOperators

namespace GoldbachT12.L16.RoughPrimeBranch

noncomputable section

variable {d b : ℕ} (r : RoughPrimeBranch d b)

def stopCondition (X i u : ℕ) (v : Fin d → ℕ) (p : ℕ) : Prop :=
  0 < u ∧ v ∈ factorLabels d u ∧ u*p ≤ X ∧ Rough p (v (r.slot i)) ∧
    ∀ g ∈ r.windows, g.Holds (p*u) (restoreFactor (r.slot i) p v)

theorem exists_stop_interval {N : ℕ} (hN : 0 < N) (X i u : ℕ) (v : Fin d → ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ b ≤ 2*N ∧ ∀ p : ℕ,
      p ∈ Finset.Ico a b ↔ p ∈ Finset.Ico N (2*N) ∧ r.stopCondition X i u v p := by
  refine integer_interval_of_between (show N ≤ 2*N by omega) _ ?_
  intro l p h hNl hlp hph hl hh
  obtain ⟨hu,hv,_,_,hlw⟩ := hl
  obtain ⟨_,_,hmul,hr,hhw⟩ := hh
  have hl0 := hN.trans_le hNl
  have hp0 := hl0.trans_le hlp
  have hh0 := hp0.trans_le hph
  refine ⟨hu,hv,(Nat.mul_le_mul_left u hph).trans hmul,⟨hr.1,fun q hq ↦ ?_⟩,?_⟩
  · exact (show (p:ℝ) ≤ h by exact_mod_cast hph).trans (hr.2 q hq)
  · intro g hg
    let w : AffineLogWindow := ⟨g.output + g.factor (r.slot i), g.value u v, g.strict⟩
    have he {q : ℕ} (hq : 0 < q) : w.Holds q ↔ g.Holds (q*u) (restoreFactor (r.slot i) q v) := by
      unfold w AffineLogWindow.Holds BranchLogForm.Holds
      rw [g.restore_value (r.slot i) hq hu hv]
    exact (he hp0).mp (w.between hl0 hlp hph ((he hl0).mpr (hlw g hg)) ((he hh0).mpr (hhw g hg)))

private def stopInterval {N : ℕ} (hN : 0 < N) (X i u : ℕ) (v : Fin d → ℕ) : ℕ × ℕ :=
  let h := r.exists_stop_interval hN X i u v
  (h.choose,h.choose_spec.choose)

private theorem stopInterval_spec {N : ℕ} (hN : 0 < N) (X i u : ℕ) (v : Fin d → ℕ) :
    N ≤ (r.stopInterval hN X i u v).1 ∧ (r.stopInterval hN X i u v).2 ≤ 2*N ∧
      ∀ p : ℕ, p ∈ Finset.Ico (r.stopInterval hN X i u v).1 (r.stopInterval hN X i u v).2 ↔
        p ∈ Finset.Ico N (2*N) ∧ r.stopCondition X i u v p :=
  (r.exists_stop_interval hN X i u v).choose_spec.choose_spec

def stoppingBlock (X i : ℕ) (z Z : ℝ) (k : ℕ × ℕ) : StoppingBlock (Fin d → ℕ) (2^k.1) (2^k.2) z Z where
  M_pos := Nat.pow_pos (by decide)
  N_pos := Nat.pow_pos (by decide)
  terms := factorLabels d
  lower := fun u v ↦ (r.stopInterval (N := 2^k.2) (Nat.pow_pos (by decide : 0 < 2)) X i u v).1
  upper := fun u v ↦ (r.stopInterval (N := 2^k.2) (Nat.pow_pos (by decide : 0 < 2)) X i u v).2
  upper_le := fun u v _ ↦ (r.stopInterval_spec (N := 2^k.2) (Nat.pow_pos (by decide : 0 < 2)) X i u v).2.1
  weight := fun _ ↦ r.stoppedWeight z Z i

theorem stoppedSlot_rectangles (X : ℕ) {i : ℕ} (hi : i < b) (z Z : ℝ) (α : Torus) :
    stoppedSlotTransform X b i z Z r.slot (r.coefficient Z) α =
      ∑ k ∈ dyadicWindows X z Z, (r.stoppingBlock X i z Z k).rectangle.value α := by
  classical
  rw [stoppedSlotTransform]
  rw [sum_dyadic_windows (f := fun u p ↦ ∑ w ∈ factorLabels d u,
    r.coefficient Z (p*u) (restoreFactor (r.slot i) p w) * (roughIndicator p (w (r.slot i)) : ℂ) *
      neighborProduct z Z b i (fun j ↦ restoreFactor (r.slot i) p w (r.slot j)) *
      phase ((p*u : ℕ) : ℤ) α)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (r.stoppingBlock X i z Z k).value_eq_rectangle, StoppingBlock.value]
  rw [Finset.sum_Ico_eq_sum_range, show 2 * 2^k.1 - 2^k.1 = 2^k.1 by omega]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  set U : ℕ := 2^k.1 + u with hUdef
  have hU : 0 < U := by rw [hUdef]; exact Nat.add_pos_left (Nat.pow_pos (by decide)) _
  have hpN : p ∈ Finset.Ico (2^k.2) (2*2^k.2) := (Finset.mem_filter.mp hp).1
  have he (w : Fin d → ℕ) (hw : w ∈ factorLabels d U) :
      p ∈ Finset.Ico ((r.stoppingBlock X i z Z k).lower U w) ((r.stoppingBlock X i z Z k).upper U w) ↔
        U*p ≤ X ∧ Rough p (w (r.slot i)) ∧ ∀ g ∈ r.windows, g.Holds (p*U) (restoreFactor (r.slot i) p w) := by
    have hs := (r.stopInterval_spec (N := 2^k.2) (Nat.pow_pos (by decide : 0 < 2)) X i U w).2.2 p
    simpa only [stoppingBlock, stopCondition, hpN, hU, hw, true_and] using hs
  rw [Finset.sum_mul, show (r.stoppingBlock X i z Z k).terms = factorLabels d by rfl]
  by_cases hX : U*p ≤ X
  · rw [if_pos hX]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [r.stopped_integrand hi]
    have hphase : phase ((p*U : ℕ) : ℤ) α = phase ((U:ℤ)*p) α := by rw [Nat.cast_mul, mul_comm]
    rw [hphase]
    by_cases h : Rough p (w (r.slot i)) ∧ ∀ g ∈ r.windows, g.Holds (p*U) (restoreFactor (r.slot i) p w)
    · have hm := (he w hw).2 ⟨hX,h⟩
      rw [if_pos h, if_pos hm, mul_one]
      rfl
    · have hm := fun hh ↦ h ((he w hw).1 hh).2
      rw [if_neg h, if_neg hm, mul_zero]
  · rw [if_neg hX]
    symm
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hm := fun hh ↦ hX ((he w hw).1 hh).1
    rw [if_neg hm, mul_zero, zero_mul]

#print axioms exists_stop_interval
#print axioms stoppedSlot_rectangles

end
end GoldbachT12.L16.RoughPrimeBranch
