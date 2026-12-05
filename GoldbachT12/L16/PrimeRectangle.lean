import GoldbachT12.L16.IntervalFourier
import GoldbachT12.L16.DivisorMoments
import GoldbachT12.L15.Mixture

/-! Converting an interval-restricted stopping block to the exact L15 prime rectangle. -/

open scoped BigOperators

namespace GoldbachT12.L16

noncomputable section

structure StoppingBlock (ι : Type*) (M N : ℕ) (z Z : ℝ) where
  M_pos : 0 < M
  N_pos : 0 < N
  terms : ℕ → Finset ι
  lower : ℕ → ι → ℕ
  upper : ℕ → ι → ℕ
  upper_le : ∀ u, ∀ j ∈ terms u, upper u j ≤ 2*N
  weight : ℕ → ι → ℂ

namespace StoppingBlock

variable {ι : Type*} {M N : ℕ} {z Z : ℝ} (d : StoppingBlock ι M N z Z)

abbrev modulus (N : ℕ) := 2*N+1

def primes (N : ℕ) (z Z : ℝ) : Finset ℕ :=
  (Finset.Ico N (2*N)).filter (fun p : ℕ ↦ Nat.Prime p ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z)

def longWeight (k u : ℕ) : ℂ :=
  ∑ j ∈ d.terms u, d.weight u j * intervalCoefficient (d.lower u j) (d.upper u j) (k : ZMod (modulus N)) /
    (modeWeight (k : ZMod (modulus N)) : ℂ)

def shortWeight (N k p : ℕ) : ℂ := ZMod.stdAddChar ((k : ZMod (modulus N)) * (p : ZMod (modulus N)))

def rectangle : L15.PrimeRectangle where
  M := M
  N := N
  M_pos := d.M_pos
  N_pos := d.N_pos
  short := primes N z Z
  short_box := Finset.filter_subset _ _
  short_prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2.1
  modes := Finset.range (modulus N)
  coefficient := fun k ↦ modeWeight (k : ZMod (modulus N))
  longWeight := d.longWeight
  shortWeight := shortWeight N

def value (α : Torus) : ℂ :=
  ∑ u ∈ Finset.range M, ∑ p ∈ primes N z Z,
    (∑ j ∈ d.terms (M+u), d.weight (M+u) j *
      (if p ∈ Finset.Ico (d.lower (M+u) j) (d.upper (M+u) j) then 1 else 0)) *
      phase ((M+u : ℕ) * p : ℤ) α

theorem shortWeight_norm (k p : ℕ) : ‖d.rectangle.shortWeight k p‖ = 1 := by
  simp only [rectangle, shortWeight, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem total_modeWeight :
    ∑ k ∈ d.rectangle.modes, ‖d.rectangle.coefficient k‖ ≤ 4*(1+Real.log (modulus N)) := by
  simpa only [rectangle, Complex.norm_real, Real.norm_of_nonneg (modeWeight_pos _).le, ← sum_zmod_eq_range]
    using (sum_modeWeight_le (q := modulus N))

theorem longWeight_norm_le (u k : ℕ) : ‖d.longWeight k u‖ ≤ ∑ j ∈ d.terms u, ‖d.weight u j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj ↦ ?_))
  have he := interval_coefficient_le (d.lower u j) (d.upper u j)
    ((d.upper_le u j hj).trans (Nat.le_succ _)) (k : ZMod (modulus N))
  have hp := modeWeight_pos (k : ZMod (modulus N))
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

private theorem stop_mask_identity (u p : ℕ) (hp : p < modulus N) :
    (∑ j ∈ d.terms u, d.weight u j * (if p ∈ Finset.Ico (d.lower u j) (d.upper u j) then 1 else 0)) =
      ∑ k ∈ Finset.range (modulus N), (modeWeight (k : ZMod (modulus N)) : ℂ) *
        d.longWeight k u * shortWeight N k p := by
  have hmask (j : ι) : (if p ∈ Finset.Ico (d.lower u j) (d.upper u j) then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.range (modulus N), intervalCoefficient (d.lower u j) (d.upper u j) (k : ZMod (modulus N)) *
        shortWeight N k p := by
    have h := interval_fourier (d.lower u j) (d.upper u j) (p : ZMod (modulus N))
    simpa only [intervalMask, ZMod.val_natCast_of_lt hp, sum_zmod_eq_range, shortWeight] using h
  simp_rw [hmask, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [longWeight, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (modeWeight (k : ZMod (modulus N)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (modeWeight_pos _).ne'
  field_simp

theorem value_eq_rectangle (α : Torus) : d.value α = d.rectangle.value α := by
  rw [value, L15.PrimeRectangle.value]
  have h (u p : ℕ) (hp : p ∈ primes N z Z) := d.stop_mask_identity (M+u) p
    ((Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.lt_succ_self _))
  calc
    _ = ∑ u ∈ Finset.range M, ∑ p ∈ primes N z Z, ∑ k ∈ Finset.range (modulus N),
        (modeWeight (k : ZMod (modulus N)) : ℂ) * d.longWeight k (M+u) * shortWeight N k p *
          phase ((M+u : ℕ) * p : ℤ) α := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [h u p hp, Finset.sum_mul]
    _ = _ := by
      simp_rw [Finset.sum_comm (s := primes N z Z) (t := Finset.range (modulus N))]
      rw [Finset.sum_comm]
      simp only [rectangle, L15.PrimeRectangle.mode, L15.rectangleMode, L15.shortMode,
        Nat.cast_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun p _ ↦ by ring

end StoppingBlock

#print axioms StoppingBlock.shortWeight_norm
#print axioms StoppingBlock.total_modeWeight
#print axioms StoppingBlock.longWeight_norm_le
#print axioms StoppingBlock.value_eq_rectangle

end
end GoldbachT12.L16
