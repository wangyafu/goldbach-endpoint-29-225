import GoldbachT12.L15.PrimeRows
import Mathlib.MeasureTheory.Integral.Prod

/-! Continuous Schur estimates on measurable subsets of the circle. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem integrable_of_continuous_compact {T E : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [CompactSpace T] [NormedAddCommGroup E] {μ : Measure T}
    [IsFiniteMeasure μ] {f : T → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem symmetric_schur {V : Set Torus} (hV : MeasurableSet V) {K : Torus × Torus → ℝ}
    (hK : Continuous K) (hK₀ : ∀ x, 0 ≤ K x) (hKswap : ∀ x y, K (y, x) = K (x, y))
    {z : Torus → ℂ} (hz : Continuous z) {B : ℝ}
    (hrow : ∀ x ∈ V, ∫ y in V, K (x, y) ∂haar ≤ B) :
    ∫ xy : Torus × Torus, ‖z xy.1‖ * ‖z xy.2‖ * K xy
        ∂((haar.restrict V).prod (haar.restrict V)) ≤ B * ∫ x in V, ‖z x‖^2 ∂haar := by
  let μ := haar.restrict V
  let f (xy : Torus × Torus) := ‖z xy.1‖^2 * K xy
  have hfcont : Continuous f := ((hz.comp continuous_fst).norm.pow 2).mul hK
  have hfi : Integrable f (μ.prod μ) := integrable_of_continuous_compact hfcont
  have hfi' : Integrable (fun xy : Torus × Torus ↦ f xy.swap) (μ.prod μ) :=
    integrable_of_continuous_compact (hfcont.comp continuous_swap)
  have hinner : (fun x ↦ ∫ y, f (x, y) ∂μ) = (fun x ↦ ‖z x‖^2 * ∫ y, K (x, y) ∂μ) := by
    funext x
    change (∫ y, ‖z x‖^2 * K (x, y) ∂μ) = _
    rw [integral_const_mul]
  have hleft : Integrable (fun xy : Torus × Torus ↦ ‖z xy.1‖ * ‖z xy.2‖ * K xy) (μ.prod μ) :=
    integrable_of_continuous_compact (((hz.comp continuous_fst).norm.mul
      (hz.comp continuous_snd).norm).mul hK)
  change ∫ xy : Torus × Torus, ‖z xy.1‖ * ‖z xy.2‖ * K xy ∂(μ.prod μ) ≤ _
  calc
    _ ≤ ∫ xy : Torus × Torus, (1 / 2 : ℝ) * (f xy + f xy.swap) ∂(μ.prod μ) := by
      refine integral_mono hleft ((hfi.add hfi').const_mul _) fun xy ↦ ?_
      obtain ⟨x, y⟩ := xy
      have hab : ‖z x‖ * ‖z y‖ ≤ (1 / 2 : ℝ) * (‖z x‖^2 + ‖z y‖^2) := by
        nlinarith [sq_nonneg (‖z x‖ - ‖z y‖)]
      dsimp only [f, Prod.swap]
      rw [hKswap x y, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hab (hK₀ (x, y))
    _ = ∫ xy : Torus × Torus, f xy ∂(μ.prod μ) := by
      rw [integral_const_mul, integral_add hfi hfi', integral_prod_swap f]
      ring
    _ = ∫ x in V, ‖z x‖^2 * (∫ y in V, K (x, y) ∂haar) ∂haar := by
      rw [integral_prod f hfi, hinner]
    _ ≤ ∫ x in V, ‖z x‖^2 * B ∂haar := by
      refine setIntegral_mono_on ?_ (integrable_of_continuous_compact ((hz.norm.pow 2).mul_const B))
        hV (fun x hx ↦ mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _))
      have h := hfi.integral_prod_left
      rw [hinner] at h
      exact h
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- The quadratic pairing for a finite family, written as an integral on the product circle. -/
theorem pairing_square_integral {ι : Type*} (I : Finset ι) (k : ι → ℝ)
    (g : ι → Torus → ℂ) (hg : ∀ i ∈ I, Continuous (g i)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    ((∑ i ∈ I, k i * ‖∫ x, g i x ∂μ‖^2 : ℝ) : ℂ) =
      ∫ xy : Torus × Torus, ∑ i ∈ I, (k i : ℂ) * (g i xy.1 * conj (g i xy.2)) ∂(μ.prod μ) := by
  rw [Complex.ofReal_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', integral_const_mul]
    rw [integral_prod_mul (g i) (fun y ↦ conj (g i y)), integral_conj]
  · intro i hi
    exact integrable_of_continuous_compact (continuous_const.mul
      (((hg i hi).comp continuous_fst).mul (Complex.continuous_conj.comp ((hg i hi).comp continuous_snd))))

def shortMode (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x : Torus) : ℂ :=
  ∑ n ∈ A, b n * phase (u * n) x

theorem continuous_shortMode (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) : Continuous (shortMode A b u) :=
  continuous_finsetSum _ (fun _ _ ↦ continuous_const.mul (continuous_phase _))

def symmetricKernel (H : ℕ) (A : Finset ℕ) (xy : Torus × Torus) : ℝ :=
  ∑ n ∈ A, ∑ m ∈ A, fejerKernel H ((n : ℤ) • xy.1 - (m : ℤ) • xy.2)

theorem symmetricKernel_continuous (H : ℕ) (A : Finset ℕ) : Continuous (symmetricKernel H A) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ (continuous_fejerKernel H).comp
    (((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd))

theorem symmetricKernel_nonneg (H : ℕ) (A : Finset ℕ) (xy : Torus × Torus) : 0 ≤ symmetricKernel H A xy :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ fejerKernel_nonneg ..

theorem symmetricKernel_swap (H : ℕ) (A : Finset ℕ) (x y : Torus) :
    symmetricKernel H A (y, x) = symmetricKernel H A (x, y) := by
  unfold symmetricKernel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  change fejerKernel H ((m : ℤ) • y - (n : ℤ) • x) = fejerKernel H ((n : ℤ) • x - (m : ℤ) • y)
  rw [← neg_sub ((n : ℤ) • x), fejerKernel_neg]

private theorem phase_pair (u : ℤ) (n m : ℕ) (x y : Torus) :
    phase (u * n) x * conj (phase (u * m) y) = phase u ((n : ℤ) • x - (m : ℤ) • y) := by
  rw [phase_sub_arg, phase_mul, phase_mul]

theorem short_gram_expansion (H : ℕ) (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x y : Torus) :
    ∑ j ∈ rowFrequencies H, (fejerCoeff H j : ℂ) *
        (shortMode A b (u + j) x * conj (shortMode A b (u + j) y)) =
      ∑ n ∈ A, ∑ m ∈ A, (b n * conj (b m)) * (phase u ((n : ℤ) • x - (m : ℤ) • y) *
        fejerKernel H ((n : ℤ) • x - (m : ℤ) • y)) := by
  simp only [shortMode, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := rowFrequencies H) (t := A)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm (s := rowFrequencies H) (t := A)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fejer_expansion, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    _ = (b n * conj (b m)) * ((fejerCoeff H j : ℂ) *
        (phase ((u+j)*n) x * conj (phase ((u+j)*m) y))) := by ring
    _ = _ := by rw [phase_pair, phase_add]; ring

theorem norm_short_gram_le (H : ℕ) (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x y : Torus)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n ∈ A, ‖b n‖ ≤ B) :
    ‖∑ j ∈ rowFrequencies H, (fejerCoeff H j : ℂ) *
        (shortMode A b (u + j) x * conj (shortMode A b (u + j) y))‖ ≤
      B^2 * symmetricKernel H A (x, y) := by
  rw [short_gram_expansion, symmetricKernel, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  simp only [norm_mul, Complex.norm_conj, norm_phase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (fejerKernel_nonneg ..), pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb m hm) (norm_nonneg _) hB)
    (fejerKernel_nonneg ..)

#print axioms symmetric_schur
#print axioms pairing_square_integral
#print axioms norm_short_gram_le

end
end L15
end GoldbachT12
