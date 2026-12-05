import GoldbachT12.L16.Stopping
import Mathlib.Data.Finset.Max

/-! Each stopped variable sees a single integer interval after the other variables are fixed. -/

open scoped BigOperators

namespace GoldbachT12.L16

structure AffineLogWindow where
  slope : ℝ
  intercept : ℝ
  strict : Bool

def AffineLogWindow.Holds (w : AffineLogWindow) (p : ℕ) : Prop :=
  if w.strict then w.slope * Real.log p + w.intercept < 0
  else w.slope * Real.log p + w.intercept ≤ 0

theorem AffineLogWindow.between (w : AffineLogWindow) {a x b : ℕ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hw₁ : w.Holds a) (hw₂ : w.Holds b) : w.Holds x := by
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hxr : (0:ℝ) < x := by exact_mod_cast ha.trans_le hax
  have hl := Real.log_le_log har (show (a : ℝ) ≤ x by exact_mod_cast hax)
  have hu := Real.log_le_log hxr (show (x : ℝ) ≤ b by exact_mod_cast hxb)
  have ht : w.slope * Real.log x + w.intercept ≤ w.slope * Real.log a + w.intercept ∨
      w.slope * Real.log x + w.intercept ≤ w.slope * Real.log b + w.intercept := by
    rcases le_total 0 w.slope with h | h
    · exact Or.inr (add_le_add_left (mul_le_mul_of_nonneg_left hu h) w.intercept)
    · exact Or.inl (add_le_add_left (mul_le_mul_of_nonpos_left hl h) w.intercept)
  cases h : w.strict <;> simp only [AffineLogWindow.Holds, h, Bool.false_eq_true, if_false, if_true] at *
  · exact ht.elim (·.trans hw₁) (·.trans hw₂)
  · exact ht.elim (·.trans_lt hw₁) (·.trans_lt hw₂)

theorem integer_interval_of_between {a b : ℕ} (hab : a ≤ b) (Q : ℕ → Prop)
    (hQ : ∀ {l p u : ℕ}, a ≤ l → l ≤ p → p ≤ u → Q l → Q u → Q p) :
    ∃ l r : ℕ, a ≤ l ∧ r ≤ b ∧
      ∀ p : ℕ, p ∈ Finset.Ico l r ↔ p ∈ Finset.Ico a b ∧ Q p := by
  classical
  let P := (Finset.Ico a b).filter Q
  have hp (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ico a b ∧ Q p := Finset.mem_filter
  by_cases h : P.Nonempty
  · let l := P.min' h
    let u := P.max' h
    have hl := (hp l).mp (P.min'_mem h)
    have hu := (hp u).mp (P.max'_mem h)
    refine ⟨l,u+1,(Finset.mem_Ico.mp hl.1).1,(Finset.mem_Ico.mp hu.1).2,fun p ↦ ?_⟩
    rw [← hp]
    constructor
    · intro hm
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
      have hh : p ≤ u := Nat.lt_succ_iff.mp h₂
      apply (hp p).2
      exact ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl.1).1.trans h₁, hh.trans_lt (Finset.mem_Ico.mp hu.1).2⟩,
        hQ (Finset.mem_Ico.mp hl.1).1 h₁ hh hl.2 hu.2⟩
    · intro hm
      exact Finset.mem_Ico.mpr ⟨P.min'_le p hm, Nat.lt_succ_of_le (P.le_max' p hm)⟩
  · refine ⟨a,a,le_rfl,hab,fun p ↦ ?_⟩
    rw [← hp, Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem affine_log_integer_interval {ι : Type*} (I : Finset ι) (w : ι → AffineLogWindow)
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ l r : ℕ, a ≤ l ∧ r ≤ b ∧
      ∀ p : ℕ, p ∈ Finset.Ico l r ↔ p ∈ Finset.Ico a b ∧ ∀ i ∈ I, (w i).Holds p :=
  integer_interval_of_between hab _ fun hal hlp hpu hl hu i hi ↦
    (w i).between (ha.trans_le hal) hlp hpu (hl i hi) (hu i hi)

#print axioms affine_log_integer_interval

end GoldbachT12.L16
