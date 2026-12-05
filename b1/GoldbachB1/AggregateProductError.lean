import GoldbachT12.Endpoint.LocalEndpoint
import GoldbachB1.SquareSpectrumSum

/-! Apply the L22 long-divisor estimate uniformly in a bounded family of branch
degrees, and sum the errors without a loss depending on the sharp cuts. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15 L16 L22

noncomputable section

theorem eventually_aggregateProductError (dmax bmax N : ℕ) (hbmax : 0 < bmax)
    {r t B A : ℝ} (hr : 0 < r) (ht : 0 < t) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ (Z : ℕ) (z : ℝ), (2 * (X : ℝ)) ^ t ≤ Z → 2 ≤ z →
      Real.log z ≤ c * Real.log X * Real.log (Real.log (logScale X)) / Real.log (logScale X) →
      ∀ {ι : Type*} (J : Finset ι) (d b : ι → ℕ), J.card ≤ N →
        (∀ j ∈ J, d j ≤ dmax ∧ 0 < b j ∧ b j ≤ bmax) →
        ∀ branches : (j : ι) → RoughPrimeBranch (d j) (b j), (∀ j ∈ J, ‖(branches j).scale‖ ≤ A * logScale X) →
        squareIntegral Set.univ (fun α ↦ ∑ j ∈ J, finiteTransform X (productError (branches j) z ((X : ℝ) ^ r) Z) α) ≤
          X * logScale X ^ (-B) := by
  let I := Fin (dmax + 1) × Fin bmax
  have hex (i : I) := l22_productTruncation i.1.1 (i.2.1 + 1) (by omega)
    hr ht (show 0 < B + 1 by linarith) hA
  choose c hc E hE h using hex
  have hu : (univ : Finset I).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, hbmax⟩), mem_univ _⟩
  let c₀ := univ.inf' hu c
  let E₀ := ∑ i : I, E i
  have hc₀ : 0 < c₀ := by
    obtain ⟨i, _, he⟩ := exists_mem_eq_inf' hu c
    change 0 < univ.inf' hu c
    rw [he]
    exact hc i
  have hE₀ : 0 ≤ E₀ := sum_nonneg fun i _ ↦ hE i
  have hEv := eventually_all.mpr h
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (1 : ℕ), tendsto_logScale.eventually_ge_atTop (Real.exp 1),
    tendsto_logScale.eventually_ge_atTop ((N : ℝ) ^ 2 * E₀)] with X hX hX₁ hL hNEL
  intro Z z hZ hz hzr ι J d b hJ hshape branches hscale
  have hlu : 1 ≤ Real.log (logScale X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hratio : 0 ≤ Real.log X * Real.log (Real.log (logScale X)) / Real.log (logScale X) := by
    have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX₁
    exact div_nonneg (mul_nonneg (Real.log_nonneg hx) (Real.log_nonneg hlu)) (zero_le_one.trans hlu)
  have hbranches (j : ι) (hj : j ∈ J) :
      squareIntegral Set.univ (finiteTransform X (productError (branches j) z ((X : ℝ) ^ r) Z)) ≤
        E₀ * X * logScale X ^ (-(B + 1)) := by
    obtain ⟨hd, hb₀, hb⟩ := hshape j hj
    let i : I := (⟨d j, by omega⟩, ⟨b j - 1, by omega⟩)
    have hcz : c₀ ≤ c i := inf'_le c (mem_univ i)
    have hz' : Real.log z ≤ c i * Real.log X * Real.log (Real.log (logScale X)) / Real.log (logScale X) := by
      refine hzr.trans ?_
      simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_right hcz hratio
    have hb' : i.2.1 + 1 = b j := by change b j - 1 + 1 = b j; omega
    have hbound := hX i Z z hZ hz hz'
    rw [hb'] at hbound
    have herr := (hbound (branches j) (hscale j hj)).2
    rw [squareIntegral, Measure.restrict_univ]
    have he₀ : E i ≤ E₀ := single_le_sum (fun k _ ↦ hE k) (mem_univ i)
    exact herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₀ (Nat.cast_nonneg _))
      (Real.rpow_nonneg (zero_le_one.trans (logScale_one_le hX₁)) _))
  have hsum : squareIntegral Set.univ (fun α ↦ ∑ j ∈ J, finiteTransform X (productError (branches j) z ((X : ℝ) ^ r) Z) α) ≤
      (J.card : ℝ) ^ 2 * (E₀ * X * logScale X ^ (-(B + 1))) := by
    simpa only [one_mul, norm_one, sum_const, nsmul_eq_mul, mul_one] using
      (squareIntegral_sum_mul_le J Set.univ (fun _ ↦ 1)
        (fun j ↦ finiteTransform X (productError (branches j) z ((X : ℝ) ^ r) Z))
        (fun _ _ ↦ finiteTransform_memLp _ _) hbranches)
  have hLp := zero_lt_one.trans_le (logScale_one_le hX₁)
  calc
    _ ≤ (N : ℝ) ^ 2 * (E₀ * X * logScale X ^ (-(B + 1))) := hsum.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJ) 2) (by positivity))
    _ = ((N : ℝ) ^ 2 * E₀) * (X * logScale X ^ (-(B + 1))) := by ring
    _ ≤ logScale X * (X * logScale X ^ (-(B + 1))) := mul_le_mul_of_nonneg_right hNEL (by positivity)
    _ = _ := by
      have hp : logScale X * logScale X ^ (-(B + 1)) = logScale X ^ (-B) := by
        calc
          _ = logScale X ^ (1 : ℝ) * logScale X ^ (-(B + 1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hLp, show (1 : ℝ) + -(B + 1) = -B by ring]
      rw [mul_left_comm (logScale (X : ℝ)), hp]

#print axioms eventually_aggregateProductError

end

end GoldbachT12.B1
