import GoldbachT12.L15.Schur
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The probability-weighted Fejér–Schur bound on a low-row set. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

private def addLeftEmbedding (N : ℕ) : ℕ ↪ ℕ :=
  ⟨(N + ·), fun _ _ h ↦ Nat.add_left_cancel h⟩

theorem restricted_row_le {V : Set Torus} (hV : MeasurableSet V) (p : ProbabilityWeight)
    {σ : ℝ} (hσ : 0 < σ) (hSpec : V ⊆ S p σ) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ico N (2 * N)) (x : Torus) :
    ∫ y in V, symmetricKernel (2 * M) A (x, y) ∂haar ≤
      (σ^2)⁻¹ * primeRow p M N A x := by
  let H := 2 * M
  let f (n m : ℕ) (y : Torus) := fejerKernel H ((n : ℤ) • x - (m : ℤ) • y)
  have hf (n m : ℕ) : Continuous (f n m) := (continuous_fejerKernel H).comp
    (continuous_const.sub (continuous_zsmul (m : ℤ)))
  have hf₀ (n m : ℕ) (y : Torus) : 0 ≤ f n m y := fejerKernel_nonneg ..
  let g (n m : ℕ) (y : Torus) := (σ^2)⁻¹ * (‖p.fourier y‖^2 * f n m y)
  have hg (n m : ℕ) : Integrable (g n m) haar := integrable_of_continuous_compact
    (continuous_const.mul (((continuous_probability_fourier p).norm.pow 2).mul (hf n m)))
  have hterm (n m : ℕ) : (∫ y in V, f n m y ∂haar) ≤ (σ^2)⁻¹ * probabilityFejer p H n m x := calc
    _ ≤ ∫ y in V, g n m y ∂haar := by
      refine setIntegral_mono_on (integrable_of_continuous_compact (hf n m)) (hg n m).integrableOn
        hV fun y hy ↦ ?_
      have hy' : σ ≤ ‖p.fourier y‖ := hSpec hy
      have hq : 1 ≤ (σ^2)⁻¹ * ‖p.fourier y‖^2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        gcongr
      dsimp only [g]
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hf₀ n m y) hq
    _ ≤ ∫ y, g n m y ∂haar := setIntegral_le_integral (hg n m)
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf₀ n m y)))
    _ = _ := integral_const_mul _ _
  let box := (Finset.range N).map (addLeftEmbedding N)
  have hbox : A ⊆ box := by
    intro n hn
    have hn' := Finset.mem_Ico.mp (hA hn)
    refine Finset.mem_map.mpr ⟨n - N, Finset.mem_range.mpr (by omega), ?_⟩
    change N + (n - N) = n
    omega
  change (∫ y in V, ∑ n ∈ A, ∑ m ∈ A, f n m y ∂haar) ≤ _
  rw [integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun m _ ↦ integrable_of_continuous_compact (hf n m)))]
  calc
    _ = ∑ n ∈ A, ∑ m ∈ A, ∫ y in V, f n m y ∂haar := by
      refine Finset.sum_congr rfl fun n _ ↦ integral_finsetSum _ fun m _ ↦ integrable_of_continuous_compact (hf n m)
    _ ≤ ∑ n ∈ A, ∑ m ∈ A, (σ^2)⁻¹ * probabilityFejer p H n m x :=
      Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hterm n m
    _ ≤ ∑ n ∈ box, ∑ m ∈ A, (σ^2)⁻¹ * probabilityFejer p H n m x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hbox (fun n _ _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (by positivity) (probabilityFejer_nonneg ..))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [primeRow, box, Finset.sum_map, ← Finset.mul_sum]
      rfl

private theorem weighted_short_pairing {V : Set Torus} (hV : MeasurableSet V) (M : ℕ)
    (A : Finset ℕ) (b : ℕ → ℂ) {B R : ℝ} (hB : 0 ≤ B) (hb : ∀ n ∈ A, ‖b n‖ ≤ B)
    (hR : ∀ x ∈ V, ∫ y in V, symmetricKernel (2 * M) A (x, y) ∂haar ≤ R)
    {z : Torus → ℂ} (hz : Continuous z) :
    ∑ j ∈ rowFrequencies (2 * M), fejerCoeff (2 * M) j *
        ‖∫ x in V, shortMode A b ((M : ℤ) + j) x * conj (z x) ∂haar‖^2 ≤
      B^2 * R * ∫ x in V, ‖z x‖^2 ∂haar := by
  let μ := haar.restrict V
  let J := rowFrequencies (2 * M)
  let g (j : ℤ) (x : Torus) := shortMode A b ((M : ℤ) + j) x * conj (z x)
  let K := symmetricKernel (2 * M) A
  let Q (xy : Torus × Torus) : ℂ := ∑ j ∈ J, (fejerCoeff (2 * M) j : ℂ) *
    (shortMode A b ((M : ℤ) + j) xy.1 * conj (shortMode A b ((M : ℤ) + j) xy.2))
  let f (xy : Torus × Torus) : ℂ := Q xy * (conj (z xy.1) * z xy.2)
  have hg (j : ℤ) : Continuous (g j) := (continuous_shortMode ..).mul (Complex.continuous_conj.comp hz)
  have hQ : Continuous Q := by
    unfold Q
    refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
    let hb := continuous_shortMode A b ((M : ℤ) + j)
    exact (hb.comp continuous_fst).mul (Complex.continuous_conj.comp (hb.comp continuous_snd))
  have hcont : Continuous f := hQ.mul ((Complex.continuous_conj.comp (hz.comp continuous_fst)).mul
    (hz.comp continuous_snd))
  have hEq : ((∑ j ∈ J, fejerCoeff (2 * M) j * ‖∫ x, g j x ∂μ‖^2 : ℝ) : ℂ) =
      ∫ xy, f xy ∂(μ.prod μ) := by
    rw [pairing_square_integral J _ g (fun j _ ↦ hg j) μ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
    dsimp only [f, Q, g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, starRingEnd_self_apply]
    ring
  have h₀ : 0 ≤ ∑ j ∈ J, fejerCoeff (2 * M) j * ‖∫ x, g j x ∂μ‖^2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (fejerCoeff_nonneg ..) (sq_nonneg _)
  calc
    _ = ‖∫ xy, f xy ∂(μ.prod μ)‖ := by rw [← hEq, Complex.norm_real, Real.norm_of_nonneg h₀]
    _ ≤ ∫ xy, ‖f xy‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
    _ ≤ ∫ xy, B^2 * (‖z xy.1‖ * ‖z xy.2‖ * K xy) ∂(μ.prod μ) := by
      refine integral_mono (integrable_of_continuous_compact hcont.norm)
        (integrable_of_continuous_compact (continuous_const.mul
          ((((hz.comp continuous_fst).norm).mul ((hz.comp continuous_snd).norm)).mul
            (symmetricKernel_continuous ..)))) fun xy ↦ ?_
      simp only [f, norm_mul, Complex.norm_conj]
      have hh := mul_le_mul_of_nonneg_right
        (norm_short_gram_le (2 * M) A b (M : ℤ) xy.1 xy.2 hB hb)
        (mul_nonneg (norm_nonneg (z xy.1)) (norm_nonneg (z xy.2)))
      exact hh.trans_eq (by dsimp only [K]; ring)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (symmetric_schur hV (symmetricKernel_continuous ..)
        (symmetricKernel_nonneg (2 * M) A) (symmetricKernel_swap (2 * M) A) hz hR) (sq_nonneg _)

def rectangleMode (M : ℕ) (A : Finset ℕ) (a b : ℕ → ℂ) (x : Torus) : ℂ :=
  ∑ u ∈ Finset.range M, a (M + u) * shortMode A b (M + u : ℕ) x

/-- L15 (3), with factor 2 from the choice of center at the left end of the long interval. -/
theorem integrate_lowRows_mode {V : Set Torus} (hV : MeasurableSet V) (p : ProbabilityWeight)
    {σ : ℝ} (hσ : 0 < σ) (hSpec : V ⊆ S p σ) {M : ℕ} (hM : 0 < M) (N : ℕ)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ico N (2 * N)) (a b : ℕ → ℂ)
    {B R : ℝ} (hB : 0 ≤ B) (hb : ∀ n ∈ A, ‖b n‖ ≤ B) (hR₀ : 0 ≤ R)
    (hR : ∀ x ∈ V, primeRow p M N A x ≤ R) :
    ∫ x in V, ‖rectangleMode M A a b x‖^2 ∂haar ≤
      2 * (σ^2)⁻¹ * (∑ u ∈ Finset.range M, ‖a (M + u)‖^2) * B^2 * R := by
  let z := rectangleMode M A a b
  let c (u : ℤ) := ∫ x in V, shortMode A b u x * conj (z x) ∂haar
  let μ := haar.restrict V
  let Q := ∫ x, ‖z x‖^2 ∂μ
  let J := rowFrequencies (2 * M)
  let A₂ := ∑ u ∈ Finset.range M, ‖a (M + u)‖^2
  have hz : Continuous z := continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_shortMode ..)
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq : (Q : ℂ) = ∑ u ∈ Finset.range M, a (M+u) * c (M+u : ℕ) := by
    have hc (u : ℕ) : Continuous (fun x ↦ a (M + u) *
        (shortMode A b (M + u : ℕ) x * conj (z x))) :=
      continuous_const.mul ((continuous_shortMode ..).mul (Complex.continuous_conj.comp hz))
    calc
      _ = ∫ x, (↑(‖z x‖^2) : ℂ) ∂μ := (integral_ofReal (𝕜 := ℂ)).symm
      _ = ∫ x, ∑ u ∈ Finset.range M, a (M + u) *
          (shortMode A b (M + u : ℕ) x * conj (z x)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change ((‖z x‖^2 : ℝ) : ℂ) = _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        conv_lhs => rw [show z x = ∑ u ∈ Finset.range M, a (M + u) * shortMode A b (M + u : ℕ) x from rfl]
        rw [Finset.sum_mul]
        simp only [mul_assoc]
        rfl
      _ = _ := by
        rw [integral_finsetSum _ (fun u _ ↦ integrable_of_continuous_compact (hc u))]
        simp only [integral_const_mul, c, μ]
  have hcauchy : Q^2 ≤ A₂ * (∑ u ∈ Finset.range M, ‖c (M + u : ℕ)‖^2) := by
    have hh := norm_sum_le (Finset.range M) (fun u ↦ a (M + u) * c (M + u : ℕ))
    rw [← hq, Complex.norm_real, Real.norm_of_nonneg hQ₀] at hh
    simp only [norm_mul] at hh
    exact (pow_le_pow_left₀ hQ₀ hh 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hweights : (∑ u ∈ Finset.range M, ‖c (M + u : ℕ)‖^2) ≤
      2 * (∑ j ∈ J, fejerCoeff (2*M) j * ‖c ((M : ℤ) + j)‖^2) := by
    let embedding : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ hh ↦ Int.ofNat.inj hh⟩
    have hsub : (Finset.range M).map embedding ⊆ J := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj
      have hu' := Finset.mem_range.mp hu
      apply Finset.mem_Ioo.mpr
      change -(↑(2 * M) : ℤ) < (u : ℤ) ∧ (u : ℤ) < ↑(2 * M)
      omega
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ u ∈ Finset.range M, 2 * (fejerCoeff (2*M) u * ‖c ((M : ℤ) + u)‖^2) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hf := fejerCoeff_half hM (Nat.le_add_right M u) (by have hh := Finset.mem_range.mp hu; omega)
        have hc : ((M + u : ℕ) : ℤ) - M = u := by omega
        rw [hc] at hf
        push_cast
        exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ 2 * fejerCoeff (2*M) u)).trans_eq
          (by ring)
      _ = ∑ j ∈ (Finset.range M).map embedding, 2 * (fejerCoeff (2*M) j * ‖c ((M : ℤ) + j)‖^2) :=
        (Finset.sum_map (Finset.range M) embedding
          (fun j ↦ 2 * (fejerCoeff (2*M) j * ‖c ((M : ℤ) + j)‖^2))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mul_nonneg (by norm_num) (mul_nonneg (fejerCoeff_nonneg ..) (sq_nonneg _))
  have hSchur := weighted_short_pairing hV M A b hB hb (R := (σ^2)⁻¹ * R)
    (fun x hx ↦ (restricted_row_le hV p hσ hSpec M N A hA x).trans
      (mul_le_mul_of_nonneg_left (hR x hx) (by positivity))) hz
  have hbound : Q^2 ≤ (2 * (σ^2)⁻¹ * A₂ * B^2 * R) * Q := calc
    _ ≤ A₂ * (2 * ∑ j ∈ J, fejerCoeff (2*M) j * ‖c ((M : ℤ) + j)‖^2) :=
      hcauchy.trans (mul_le_mul_of_nonneg_left hweights hA₂)
    _ ≤ A₂ * (2 * (B^2 * ((σ^2)⁻¹ * R) * Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSchur (by norm_num)) hA₂
    _ = _ := by ring
  change Q ≤ 2 * (σ^2)⁻¹ * A₂ * B^2 * R
  by_cases hq₀ : Q = 0
  · rw [hq₀]
    positivity
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne hQ₀ (Ne.symm hq₀))).mp
    nlinarith only [hbound]

#print axioms restricted_row_le
#print axioms integrate_lowRows_mode

end
end L15
end GoldbachT12
