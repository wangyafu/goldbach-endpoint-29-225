import GoldbachT12.L15.Fourier
import Mathlib.Data.Int.Interval

/-! The finite triangular weights, their nonnegative kernel and the probability correlation. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def fejerCoeff (H : ℕ) (j : ℤ) : ℝ := ((H - j.natAbs : ℕ) : ℝ) / H

def fejerKernel (H : ℕ) (α : Torus) : ℝ := ‖dirichletPrefix H α‖ ^ 2 / H

theorem fejerKernel_nonneg (H : ℕ) (α : Torus) : 0 ≤ fejerKernel H α := by
  unfold fejerKernel
  positivity

theorem fejerKernel_neg (H : ℕ) (α : Torus) : fejerKernel H (-α) = fejerKernel H α := by
  simp only [fejerKernel, ← norm_dirichletBlock_eq H, norm_dirichletBlock_neg]

theorem fejerCoeff_nonneg (H : ℕ) (j : ℤ) : 0 ≤ fejerCoeff H j := by
  unfold fejerCoeff
  positivity

theorem fejerCoeff_le_one {H : ℕ} (hH : 0 < H) (j : ℤ) : fejerCoeff H j ≤ 1 := by
  unfold fejerCoeff
  rw [div_le_one (by exact_mod_cast hH)]
  exact_mod_cast Nat.sub_le H j.natAbs

theorem fejerCoeff_zero {H : ℕ} (hH : 0 < H) : fejerCoeff H 0 = 1 := by
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  simp [fejerCoeff, hH']

theorem fejerCoeff_half {M u : ℕ} (hM : 0 < M) (hMu : M ≤ u) (hu : u < 2 * M) :
    1 / 2 ≤ fejerCoeff (2 * M) ((u : ℤ) - M) := by
  have h : ((u : ℤ) - M).natAbs = u - M := by omega
  rw [fejerCoeff, h, le_div_iff₀ (by positivity)]
  have hh : M ≤ 2 * M - (u - M) := by omega
  push_cast
  linarith [show (M : ℝ) ≤ (↑(2 * M - (u - M)) : ℝ) by exact_mod_cast hh]

private def difference (ab : ℕ × ℕ) : ℤ := (ab.1 : ℤ) - ab.2

private theorem difference_fiber_card (H : ℕ) (j : ℤ) :
    (((Finset.range H).product (Finset.range H)).filter (fun ab ↦ difference ab = j)).card =
      H - j.natAbs := by
  let a := j.toNat
  let b := (-j).toNat
  have hab : a + b = j.natAbs := Int.toNat_add_toNat_neg_eq_natAbs j
  have hj : (a : ℤ) - b = j := by dsimp [a, b]; omega
  have hmin : a = 0 ∨ b = 0 := by dsimp [a, b]; omega
  rw [← hab, ← Finset.card_range (H - (a + b))]
  refine Finset.card_nbij' (fun ab ↦ ab.1 - a) (fun k ↦ (k + a, k + b)) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    have hm := Finset.mem_filter.mp huv
    have h := Finset.mem_product.mp hm.1
    have hu := Finset.mem_range.mp h.1
    have hv := Finset.mem_range.mp h.2
    have hd := hm.2
    change (u : ℤ) - v = j at hd
    apply Finset.mem_range.mpr
    change u - a < H - (a + b)
    rcases hmin with ha | hb <;> omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show k + a < H by omega),
      Finset.mem_range.mpr (show k + b < H by omega)⟩, ?_⟩
    change ((k + a : ℕ) : ℤ) - (k + b : ℕ) = j
    omega
  · intro ⟨u, v⟩ huv
    have hd := (Finset.mem_filter.mp huv).2
    change (u : ℤ) - v = j at hd
    apply Prod.ext <;> dsimp <;> omega
  · intro k _
    exact Nat.add_sub_cancel k a

theorem fejer_expansion (H : ℕ) (α : Torus) :
    (fejerKernel H α : ℂ) =
      ∑ j ∈ Finset.Ioo (-(H : ℤ)) H, (fejerCoeff H j : ℂ) * phase j α := by
  let P := (Finset.range H).product (Finset.range H)
  let J := Finset.Ioo (-(H : ℤ)) H
  have hd (ab : ℕ × ℕ) (hab : ab ∈ P) : difference ab ∈ J := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    apply Finset.mem_Ioo.mpr
    dsimp [difference]
    omega
  have hs : (∑ n ∈ Finset.range H, ∑ m ∈ Finset.range H, phase ((n : ℤ) - m) α) =
      ∑ j ∈ J, ((↑(H - j.natAbs) : ℂ)) * phase j α := calc
    _ = ∑ ab ∈ P, phase (difference ab) α := by
      exact (Finset.sum_product' (Finset.range H) (Finset.range H)
        (fun n m ↦ phase ((n : ℤ) - m) α)).symm
    _ = ∑ j ∈ J, ∑ _ab ∈ P with difference _ab = j, phase j α :=
      (Finset.sum_fiberwise_of_maps_to' hd (fun j ↦ phase j α)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, difference_fiber_card, nsmul_eq_mul]
  have hsq := norm_sum_phase_sq (Finset.range H) (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℤ)) α
  simp only [one_mul, map_one] at hsq
  change ((‖dirichletPrefix H α‖ ^ 2 : ℝ) : ℂ) = _ at hsq
  rw [fejerKernel, Complex.ofReal_div, hsq, hs, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fejerCoeff, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  ring

/-- Autocorrelation at `h` with the convention `h = x-y`. -/
def correlation (p : ProbabilityWeight) (h : ℤ) : ℝ :=
  ∑ x ∈ p.coeff.support, ∑ y ∈ p.coeff.support,
    if x - y = h then p.coeff x * p.coeff y else 0

theorem correlation_nonneg (p : ProbabilityWeight) (h : ℤ) : 0 ≤ correlation p h := by
  unfold correlation
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split
  · exact mul_nonneg (p.nonneg x) (p.nonneg y)
  · rfl

theorem correlation_zero (p : ProbabilityWeight) : correlation p 0 = p.squareMass := by
  classical
  simp only [correlation, ProbabilityWeight.squareMass, sub_eq_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [pow_two]
  · intro y _ hy
    exact if_neg hy.symm
  · intro h; exact (h hx).elim

theorem integral_probability_character (p : ProbabilityWeight) (h : ℤ) :
    ∫ α : Torus, (↑(‖p.fourier α‖ ^ 2) : ℂ) * phase (-h) α ∂haar = (correlation p h : ℂ) := by
  have hterm (x y : ℤ) : Integrable (fun α : Torus ↦
      (p.coeff x : ℂ) * (p.coeff y : ℂ) * phase (x - y - h) α) haar :=
    (continuous_const.mul (continuous_phase (x - y - h))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ProbabilityWeight.fourier, fourierSum, norm_sum_phase_sq, Complex.conj_ofReal,
    Finset.sum_mul, mul_assoc, ← phase_add, ← sub_eq_add_neg]
  simp only [← mul_assoc]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ (fun y _ ↦ hterm x y))]
  simp only [correlation, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ (fun y _ ↦ hterm x y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul, integral_phase]
  by_cases hxy : x - y = h <;> simp [sub_eq_zero, hxy]

#print axioms fejer_expansion
#print axioms fejerCoeff_half
#print axioms correlation_zero
#print axioms integral_probability_character

end
end L15
end GoldbachT12
