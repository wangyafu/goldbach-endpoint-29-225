import GoldbachT12.L16.AffineIntervals
import GoldbachT12.L16.Decomposition
import Mathlib.Algebra.BigOperators.Associated

/-! A labelled branch with marked primes and affine windows in the logarithms. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

structure BranchLogForm (d : ℕ) where
  output : ℝ
  factor : Fin d → ℝ
  intercept : ℝ
  strict : Bool

def BranchLogForm.value {d : ℕ} (g : BranchLogForm d) (n : ℕ) (v : Fin d → ℕ) : ℝ :=
  g.output * Real.log n + (∑ j, g.factor j * Real.log (v j)) + g.intercept

def BranchLogForm.Holds {d : ℕ} (g : BranchLogForm d) (n : ℕ) (v : Fin d → ℕ) : Prop :=
  if g.strict then g.value n v < 0 else g.value n v ≤ 0

theorem factorLabels_pos {d u : ℕ} {v : Fin d → ℕ} (hu : 0 < u) (hv : v ∈ factorLabels d u) (i : Fin d) :
    0 < v i := Nat.pos_of_dvd_of_pos (factorLabels_dvd hv i) hu

theorem BranchLogForm.restore_value {d u p : ℕ} (g : BranchLogForm d) (i : Fin d)
    {v : Fin d → ℕ} (hp : 0 < p) (hu : 0 < u) (hv : v ∈ factorLabels d u) :
    g.value (p*u) (restoreFactor i p v) = (g.output + g.factor i) * Real.log p + g.value u v := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hi' : (v i : ℝ) ≠ 0 := by exact_mod_cast (factorLabels_pos hu hv i).ne'
  have he (j : Fin d) : Real.log (restoreFactor i p v j : ℝ) = Real.log (v j) +
      if j = i then Real.log p else 0 := by
    by_cases h : j = i
    · subst j
      simp only [restoreFactor, Function.update_self, Nat.cast_mul, Real.log_mul hp' hi', if_true]
      ring
    · simp [restoreFactor, h]
  simp only [BranchLogForm.value, Nat.cast_mul, Real.log_mul hp' hu']
  simp_rw [he, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  ring

structure RoughPrimeBranch (d b : ℕ) where
  slot : ℕ → Fin d
  slot_injective : Set.InjOn slot (Set.Iio b)
  marked : Finset (Fin d)
  partition : ∀ j : Fin d, j ∈ marked ∨ ∃ i : ℕ, i < b ∧ slot i = j
  marked_disjoint : ∀ i < b, slot i ∉ marked
  windows : Finset (BranchLogForm d)
  scale : ℂ

namespace RoughPrimeBranch

variable {d b : ℕ} (r : RoughPrimeBranch d b)

def markedCondition (Z : ℝ) (v : Fin d → ℕ) : Prop :=
  ∀ j ∈ r.marked, Nat.Prime (v j) ∧ Z ≤ (v j : ℝ)

def coefficient (Z : ℝ) (n : ℕ) (v : Fin d → ℕ) : ℂ := by
  classical
  exact if r.markedCondition Z v ∧ ∀ g ∈ r.windows, g.Holds n v then r.scale else 0

theorem coefficient_norm_le (Z : ℝ) (n : ℕ) (v : Fin d → ℕ) : ‖r.coefficient Z n v‖ ≤ ‖r.scale‖ := by
  unfold coefficient
  split <;> simp

def stoppedWeight (z Z : ℝ) (i : ℕ) (v : Fin d → ℕ) : ℂ := by
  classical
  exact (if r.markedCondition Z v then r.scale else 0) * neighborProduct z Z b i (fun j ↦ v (r.slot j))

theorem norm_neighborProduct_le (z Z : ℝ) (i : ℕ) (v : ℕ → ℕ) : ‖neighborProduct z Z b i v‖ ≤ 1 := by
  have h (z : ℝ) (s : Finset ℕ) : ‖∏ j ∈ s, (roughIndicator z (v j) : ℂ)‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
    unfold roughIndicator
    split <;> simp
  rw [neighborProduct, norm_mul]
  exact mul_le_one₀ (h _ _) (norm_nonneg _) (h _ _)

theorem stoppedWeight_norm_le (z Z : ℝ) (i : ℕ) (v : Fin d → ℕ) : ‖r.stoppedWeight z Z i v‖ ≤ ‖r.scale‖ := by
  rw [stoppedWeight, norm_mul]
  split
  · exact (mul_le_mul_of_nonneg_left (norm_neighborProduct_le z Z i _) (norm_nonneg _)).trans_eq (mul_one _)
  · simp

private theorem mark_restore {i : ℕ} (hi : i < b) (Z : ℝ) (v : Fin d → ℕ) (p : ℕ) :
    r.markedCondition Z (restoreFactor (r.slot i) p v) ↔ r.markedCondition Z v := by
  have he (j : Fin d) (hj : j ∈ r.marked) : j ≠ r.slot i := fun h ↦ r.marked_disjoint i hi (h ▸ hj)
  simp only [markedCondition, restoreFactor]
  constructor
  · exact fun h j hj ↦ by simpa only [Function.update_of_ne (he j hj)] using h j hj
  · exact fun h j hj ↦ by simpa only [Function.update_of_ne (he j hj)] using h j hj

private theorem neighbors_restore {i : ℕ} (hi : i < b) (z Z : ℝ) (v : Fin d → ℕ) (p : ℕ) :
    neighborProduct z Z b i (fun j ↦ restoreFactor (r.slot i) p v (r.slot j)) =
      neighborProduct z Z b i (fun j ↦ v (r.slot j)) := by
  have he (j : ℕ) (hj : j < b) (hne : j ≠ i) : r.slot j ≠ r.slot i := fun h ↦ hne (r.slot_injective hj hi h)
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji := Finset.mem_range.mp hj
    simp only [restoreFactor, Function.update_of_ne (he j (hji.trans hi) hji.ne)]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hij,hjb⟩ := Finset.mem_Ico.mp hj
    simp only [restoreFactor, Function.update_of_ne (he j hjb (by omega))]

theorem stopped_integrand {i : ℕ} (hi : i < b) (z Z : ℝ) (u p : ℕ) (v : Fin d → ℕ) :
    r.coefficient Z (p*u) (restoreFactor (r.slot i) p v) * (roughIndicator p (v (r.slot i)) : ℂ) *
      neighborProduct z Z b i (fun j ↦ restoreFactor (r.slot i) p v (r.slot j)) =
    (by
      classical
      exact if (Rough p (v (r.slot i)) ∧ ∀ g ∈ r.windows, g.Holds (p*u) (restoreFactor (r.slot i) p v))
        then r.stoppedWeight z Z i v else 0) := by
  classical
  rw [neighbors_restore r hi]
  simp only [coefficient, stoppedWeight, mark_restore r hi, roughIndicator]
  by_cases h : r.markedCondition Z v <;> by_cases h₁ : Rough p (v (r.slot i)) <;>
    by_cases h₂ : ∀ g ∈ r.windows, g.Holds (p*u) (restoreFactor (r.slot i) p v) <;>
    simp [h,h₁,h₂]

theorem roughPart_support {n : ℕ} (hn : 0 < n) (Z : ℝ) :
    roughPart Z b r.slot (r.coefficient Z) n ≠ 0 → Rough Z n := by
  classical
  intro h
  obtain ⟨v,hv,hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hco := (mul_ne_zero_iff.mp hterm).1
  have hrough := (mul_ne_zero_iff.mp hterm).2
  have hm : r.markedCondition Z v := by
    by_contra nh
    exact hco (by simp [coefficient, nh])
  refine ⟨hn.ne',fun p hp ↦ ?_⟩
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [← (mem_factorLabels.mp hv).1] at hpd
  obtain ⟨j,_,hd⟩ := ((Nat.prime_iff.mp hprime).dvd_finsetProd_iff _).mp hpd
  obtain hj | ⟨i,hi,rfl⟩ := r.partition j
  · obtain ⟨hvp,hvz⟩ := hm j hj
    have he := (hvp.dvd_iff_eq hprime.ne_one).mp hd
    simpa only [he] using hvz
  · have hvr : Rough Z (v (r.slot i)) := by
      by_contra nh
      exact hrough (Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [roughIndicator,nh]))
    exact hvr.2 p (Nat.mem_primeFactors.mpr ⟨hprime,hd,hvr.1⟩)

end RoughPrimeBranch

#print axioms BranchLogForm.restore_value
#print axioms RoughPrimeBranch.stopped_integrand
#print axioms RoughPrimeBranch.roughPart_support

end
end GoldbachT12.L16
