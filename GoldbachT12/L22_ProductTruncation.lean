import GoldbachT12.L22.ProductSieve
import GoldbachT12.L22.UniformMoment

/-! L22: the uniform product cutoff in the unstopped branch, with the same exact prime rectangles. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.L22

open L16

noncomputable section

def productFreePart {d b : ℕ} (w : RoughPrimeBranch d b) (z H Z : ℝ) (n : ℕ) : ℂ :=
  ∑ v ∈ factorLabels d n, w.coefficient Z n v * ∏ i ∈ Finset.range b, (productSieve z H (v (w.slot i)) : ℂ)

def productTail {d b : ℕ} (w : RoughPrimeBranch d b) (z H Z : ℝ) (n : ℕ) : ℂ :=
  productFreePart w z H Z n - roughPart z b w.slot (w.coefficient Z) n

def productError {d b : ℕ} (w : RoughPrimeBranch d b) (z H Z : ℝ) (n : ℕ) : ℂ :=
  -(productTail w z H Z n + w.squarefreeError Z n)

theorem product_decomposition {d b : ℕ} (w : RoughPrimeBranch d b) (X Z : ℕ) {z H : ℝ}
    (hzZ : z ≤ Z) (α : Torus) :
    finiteTransform X (w.originalWeight Z) α =
      finiteTransform X (productFreePart w z H Z) α +
      (∑ k ∈ rectangleIndices b X z Z, (w.signedRectangle X z Z k).value α) +
      finiteTransform X (productError w z H Z) α := by
  have h := l16_stopping_decomposition w X Z 0 hzZ α
  simp only [finiteTransform, RoughPrimeBranch.thinError, RoughPrimeBranch.truncationError, productError, productTail,
    neg_mul, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h ⊢
  linear_combination h

theorem productTail_fourier_moment {d b : ℕ} (w : RoughPrimeBranch d b) {X : ℕ} (hX : 0 < X) (z H Z : ℝ) :
    (∫ α : Torus, ‖finiteTransform X (productTail w z H Z) α‖^2 ∂haar) ≤
      (‖w.scale‖ * ((2:ℝ)^b-1))^2 * Real.sqrt ((X:ℝ)*(1+Real.log X)^(2^(4*d)-1)) *
        Real.sqrt (∑ n ∈ Finset.Ioc 0 X, (longDivisorCount z H n : ℝ)^(4*b)) := by
  unfold finiteTransform productTail productFreePart roughPart
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact sieve_fourier_L2_error_of_bound X b d (productSieve z H) (longDivisorCount z H) hX
    (norm_nonneg _) (factorLabels d) (fun _ v j ↦ v (w.slot j)) (w.coefficient Z) (factorLabels_card_le d)
    (fun n v _ ↦ w.coefficient_norm_le Z n v) (fun _ hn _ hv j _ ↦ productSieve_error_of_dvd hn (factorLabels_dvd hv (w.slot j)) z H)

private theorem productTail_log_bound {d b : ℕ} (w : RoughPrimeBranch d b) {X : ℕ} (hX : 0 < X)
    {z H Z B A : ℝ} (_hA : 0 ≤ A) (hscale : ‖w.scale‖ ≤ A*logScale X)
    (hm : ∑ n ∈ Finset.Ioc 0 X, (longDivisorCount z H n : ℝ)^(4*b) ≤
      (X:ℝ)*logScale X^(-(2*B+4+(2^(4*d)-1 : ℕ)))) :
    (∫ α : Torus, ‖finiteTransform X (productTail w z H Z) α‖^2 ∂haar) ≤
      (A*((2:ℝ)^b-1))^2 * X * logScale X^(-B) := by
  let L := logScale X
  let G : ℕ := 2^(4*d)-1
  let Q := 2*B+4+(G:ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (logScale_one_le hX)
  have hbase : 0 ≤ 1+Real.log (X:ℝ) := by linarith [Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)]
  have h₂ : 0 ≤ (2:ℝ)^b-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs' : (‖w.scale‖ * ((2:ℝ)^b-1))^2 ≤ (A*L*((2:ℝ)^b-1))^2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h₂) (mul_le_mul_of_nonneg_right hscale h₂) _
  have hroot : Real.sqrt ((X:ℝ)*L^G) * Real.sqrt ((X:ℝ)*L^(-Q)) = (X:ℝ)*L^(-B-2) := by
    rw [← Real.sqrt_mul (show 0 ≤ (X:ℝ)*L^G by positivity),
      show (X:ℝ)*L^G*((X:ℝ)*L^(-Q)) = (X:ℝ)^2*(L^G * L^(-Q)) by ring,
      ← Real.rpow_natCast L G, ← Real.rpow_add hL, Real.sqrt_mul (sq_nonneg (X:ℝ)),
      Real.sqrt_sq (Nat.cast_nonneg X), Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    congr 2
    dsimp [Q]
    ring
  refine (productTail_fourier_moment w hX z H Z).trans ?_
  calc
    _ ≤ (A*L*((2:ℝ)^b-1))^2 * Real.sqrt ((X:ℝ)*L^G) * Real.sqrt ((X:ℝ)*L^(-Q)) := by
      exact mul_le_mul (mul_le_mul hs' (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbase (logScale_log_ge hX) _) (Nat.cast_nonneg _))) (Real.sqrt_nonneg _) (sq_nonneg _))
        (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, hroot, show (A*L*((2:ℝ)^b-1))^2 * ((X:ℝ)*L^(-B-2)) =
        (A*((2:ℝ)^b-1))^2 * X * (L^2*L^(-B-2)) by ring,
        ← Real.rpow_natCast L 2, Nat.cast_ofNat, ← Real.rpow_add hL, show 2 + (-B-2) = -B by ring]

theorem l22_productTruncation (d b : ℕ) (hb : 0 < b) {r t B A : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hB : 0 < B) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ X : ℕ in atTop, ∀ (Z : ℕ) (z : ℝ), (2*(X:ℝ))^t ≤ Z →
      2 ≤ z → Real.log z ≤ c*Real.log X*Real.log (Real.log (logScale X)) / Real.log (logScale X) →
      ∀ w : RoughPrimeBranch d b, ‖w.scale‖ ≤ A*logScale X →
      (∀ α : Torus, finiteTransform X (w.originalWeight Z) α =
        finiteTransform X (productFreePart w z ((X:ℝ)^r) Z) α +
        (∑ k ∈ rectangleIndices b X z Z, (w.signedRectangle X z Z k).value α) +
        finiteTransform X (productError w z ((X:ℝ)^r) Z) α) ∧
      (∫ α : Torus, ‖finiteTransform X (productError w z ((X:ℝ)^r) Z) α‖^2 ∂haar) ≤ E*X*logScale X^(-B) := by
  let Q := 2*B+4+(2^(4*d)-1 : ℕ)
  have hQ : 0 < Q := by positivity
  obtain ⟨c,hc,hcm⟩ := uniform_longDivisorMoment (4*b) (by omega) hr hQ
  obtain ⟨S,hS,hsq⟩ := RoughPrimeBranch.squarefree_log_bound d b ht hB.le hA
  refine ⟨min c t,lt_min hc ht,2*((A*((2:ℝ)^b-1))^2+S),by positivity,?_⟩
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (Real.exp 1))
  filter_upwards [hcm,hsq,hlarge,eventually_ge_atTop (1:ℕ)] with X hcm hsq hlarge hX
  intro Z z hZ hz hzr w hw
  let L := logScale X
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hlogX : Real.exp 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
  have hlogX0 : 0 ≤ Real.log (X:ℝ) := (Real.exp_pos 1).le.trans hlogX
  have hLexp : Real.exp 1 ≤ L := by linarith [logScale_log_ge hX]
  have hlogL : 1 ≤ Real.log L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLexp
  have hL0 : 0 < Real.log L := by linarith
  have hv : 0 ≤ Real.log (Real.log L) / Real.log L := div_nonneg (Real.log_nonneg hlogL) hL0.le
  have hv' : Real.log (Real.log L) / Real.log L ≤ 1 := (div_le_one hL0).mpr (by linarith [Real.log_le_sub_one_of_pos hL0])
  have hzr' : Real.log z ≤ min c t * Real.log X * (Real.log (Real.log L) / Real.log L) := by
    simpa only [mul_div_assoc] using hzr
  have htr : (∫ α : Torus, ‖finiteTransform X (productTail w z ((X:ℝ)^r) Z) α‖^2 ∂haar) ≤
      (A*((2:ℝ)^b-1))^2 * X * L^(-B) := by
    apply productTail_log_bound w hX hA hw
    apply hcm z hz
    rw [mul_div_assoc]
    exact hzr'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c t) hlogX0) hv)
  have hzZ : z ≤ Z := by
    have hz0 : 0 < z := by linarith
    have hlog : Real.log z ≤ t * Real.log X := hzr'.trans (by
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right c t) hlogX0) hv' hv (mul_nonneg ht.le hlogX0))
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hz0, mul_comm t, ← Real.rpow_def_of_pos hX0] at h
    exact h.trans ((Real.rpow_le_rpow hX0.le (by linarith) ht.le).trans hZ)
  refine ⟨product_decomposition w X Z hzZ,?_⟩
  have hneg : ∀ α, finiteTransform X (productError w z ((X:ℝ)^r) Z) α =
      -finiteTransform X (fun n ↦ productTail w z ((X:ℝ)^r) Z n + w.squarefreeError Z n) α := by
    simp only [finiteTransform, productError, neg_mul, Finset.sum_neg_distrib, implies_true]
  simp_rw [hneg,norm_neg]
  refine (RoughPrimeBranch.integral_sq_finiteTransform_add_le _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add htr (hsq Z w hZ hw)) (by norm_num)).trans_eq (by ring)

#print axioms product_decomposition
#print axioms productTail_fourier_moment
#print axioms l22_productTruncation

end
end GoldbachT12.L22
