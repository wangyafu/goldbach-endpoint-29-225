import GoldbachT12.L16.BranchRectangles
import GoldbachT12.L16.LogError

/-! L16 for a branch of labelled rough factors, with sharp affine windows. -/

open scoped BigOperators ArithmeticFunction.Moebius
open MeasureTheory Filter

namespace GoldbachT12.L16

noncomputable section

def rectangleIndices (b X : ℕ) (z Z : ℝ) : Finset (ℕ × (ℕ × ℕ)) :=
  (Finset.range b).product (dyadicWindows X z Z)

def RoughPrimeBranch.signedRectangle {d b : ℕ} (r : RoughPrimeBranch d b) (X : ℕ) (z Z : ℝ)
    (k : ℕ × (ℕ × ℕ)) : L15.PrimeRectangle :=
  let a := (r.stoppingBlock X k.1 z Z k.2).rectangle
  { a with coefficient := fun m ↦ -a.coefficient m }

theorem RoughPrimeBranch.signedRectangle_value {d b : ℕ} (r : RoughPrimeBranch d b) (X : ℕ) (z Z : ℝ)
    (k : ℕ × (ℕ × ℕ)) (α : Torus) : (r.signedRectangle X z Z k).value α =
      -(r.stoppingBlock X k.1 z Z k.2).rectangle.value α := by
  simp only [L15.PrimeRectangle.value, RoughPrimeBranch.signedRectangle, neg_mul, Finset.sum_neg_distrib,
    L15.PrimeRectangle.mode]

def RoughPrimeBranch.thinError {d b : ℕ} (r : RoughPrimeBranch d b) (z : ℝ) (Z K n : ℕ) : ℂ :=
  -(r.truncationError z Z K n + r.squarefreeError Z n)

theorem l16_stopping_decomposition {d b : ℕ} (r : RoughPrimeBranch d b) (X Z K : ℕ) {z : ℝ}
    (hz : z ≤ Z) (α : Torus) :
    finiteTransform X (r.originalWeight Z) α = finiteTransform X (freePart z K b r.slot (r.coefficient Z)) α +
      (∑ k ∈ rectangleIndices b X z Z, (r.signedRectangle X z Z k).value α) +
      finiteTransform X (r.thinError z Z K) α := by
  rw [show r.originalWeight Z = (fun n ↦ if Squarefree n then roughPart Z b r.slot (r.coefficient Z) n else 0) by rfl,
    original_weight_decomposition X K b hz]
  have h (i : ℕ) (hi : i ∈ Finset.range b) := r.stoppedSlot_rectangles X (Finset.mem_range.mp hi) z Z α
  rw [Finset.sum_congr rfl h]
  simp only [rectangleIndices, Finset.product_eq_sprod, Finset.sum_product, RoughPrimeBranch.signedRectangle_value, Finset.sum_neg_distrib,
    finiteTransform, RoughPrimeBranch.thinError, RoughPrimeBranch.truncationError, RoughPrimeBranch.squarefreeError,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]

theorem logScale_log_ge {X : ℕ} (hX : 0 < X) : 1 + Real.log X ≤ logScale X := by
  unfold logScale
  have h : (0:ℝ) < X := by exact_mod_cast hX
  exact add_le_add_right (Real.log_le_log h (by linarith)) 1

theorem l16_rectangle_count (b X : ℕ) (z Z : ℝ) :
    (rectangleIndices b X z Z).card ≤ b * (Nat.log 2 X + 1)^2 := by
  simpa only [rectangleIndices, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using
    Nat.mul_le_mul_left b (dyadicWindows_card_le X z Z)

theorem l16_prefix_bound (L C D : ℝ) (hL : Real.exp 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {q : ℕ} (hμ : μ q ≠ 0) (hp : ∀ p ∈ q.primeFactors, (p:ℝ) < L^D)
    (hK : q.primeFactors.card ≤ ⌈C*Real.log L⌉₊) :
    (q:ℝ) ≤ Real.exp (D*(C+1)*(Real.log L)^2) := by
  have hL0 := (Real.exp_pos _).trans_le hL
  have hlog := Real.log_le_log (Real.exp_pos _) hL
  rw [Real.log_exp] at hlog
  have hLp : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hL
  refine (truncated_prefix_length (Real.one_le_rpow hLp hD) hμ hp hK).trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hL0 D), Real.log_rpow hL0]
  apply Real.exp_le_exp.mpr
  have hcl : (⌈C*Real.log L⌉₊:ℝ) ≤ (C+1)*Real.log L :=
    (Nat.ceil_lt_add_one (show 0 ≤ C*Real.log L by positivity)).le.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hcl (show 0 ≤ D*Real.log L by positivity)]

theorem l16_rectangle_budgets {d b : ℕ} (r : RoughPrimeBranch d b) {X : ℕ} (hX : 0 < X)
    {z Z A : ℝ} (hs : ‖r.scale‖ ≤ A*logScale X) {k : ℕ × (ℕ × ℕ)}
    (hk : k ∈ rectangleIndices b X z Z) :
    let a := r.signedRectangle X z Z k
    a.M * a.N ≤ X ∧ z/2 < (a.N:ℝ) ∧ (a.N:ℝ) < Z ∧
    (∀ p ∈ a.short, Nat.Prime p ∧ z ≤ (p:ℝ) ∧ (p:ℝ) < Z) ∧
    (∑ m ∈ a.modes, ‖a.coefficient m‖) ≤ 8*logScale X ∧
    (∀ m p, ‖a.shortWeight m p‖ ≤ 1) ∧
    (∀ m, ∑ u ∈ Finset.range a.M, ‖a.longWeight m (a.M+u)‖^2 ≤
      (A*logScale X)^2 * (2*(a.M:ℝ)) * (logScale X)^(2^(2*d)-1)) := by
  let a := r.stoppingBlock X k.1 z Z k.2
  have hb := dyadicWindows_scales (Finset.mem_product.mp hk).2
  have hM := a.M_pos
  have hN := a.N_pos
  have hMX : 2^k.2.1 ≤ X := (Nat.le_mul_of_pos_right _ hN).trans hb.1
  have hNX : 2^k.2.2 ≤ X := (Nat.le_mul_of_pos_left _ hM).trans hb.1
  have hL := logScale_one_le hX
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  change 2^k.2.1 * 2^k.2.2 ≤ X ∧ _
  refine ⟨hb.1,?_,?_,fun p hp ↦ (Finset.mem_filter.mp hp).2,?_,fun m p ↦ (a.shortWeight_norm m p).le,?_⟩
  · simpa only [RoughPrimeBranch.signedRectangle, RoughPrimeBranch.stoppingBlock, StoppingBlock.rectangle,
      Nat.cast_pow, Nat.cast_ofNat] using hb.2.1
  · simpa only [RoughPrimeBranch.signedRectangle, RoughPrimeBranch.stoppingBlock, StoppingBlock.rectangle,
      Nat.cast_pow, Nat.cast_ofNat] using hb.2.2
  · have hmod : (StoppingBlock.modulus (2^k.2.2) : ℝ) ≤ 2*(2*(X:ℝ)) := by
      have h : ((2^k.2.2 : ℕ):ℝ) ≤ X := by exact_mod_cast hNX
      unfold StoppingBlock.modulus
      push_cast at h ⊢
      linarith
    have hlog := Real.log_le_log (show 0 < (StoppingBlock.modulus (2^k.2.2) : ℝ) by positivity) hmod
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have hh := a.total_modeWeight
    simp only [RoughPrimeBranch.signedRectangle, norm_neg]
    refine hh.trans ?_
    unfold logScale at hL ⊢
    linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  · intro m
    have hlog : 1+Real.log (2*((2^k.2.1 : ℕ):ℝ)) ≤ logScale X := by
      unfold logScale
      exact add_le_add_right (Real.log_le_log (mul_pos (by norm_num) (by exact_mod_cast hM))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hMX) (by norm_num))) 1
    have h0 : 0 ≤ 1+Real.log (2*((2^k.2.1 : ℕ):ℝ)) := by
      have hM' : (1:ℝ) ≤ ((2^k.2.1 : ℕ):ℝ) := by exact_mod_cast hM
      linarith [Real.log_nonneg (show 1 ≤ 2*((2^k.2.1 : ℕ):ℝ) by linarith)]
    refine (a.longWeight_sq_le (norm_nonneg _) m d (factorLabels_card_le d)
      (fun _ v _ ↦ r.stoppedWeight_norm_le z Z k.1 v)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs _) (by positivity))
      (pow_le_pow_left₀ h0 hlog _) (by positivity) (by positivity)

theorem l16_thin_error (d b : ℕ) (hb : 0 < b) {t D B A : ℝ}
    (ht : 0 < t) (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (Z : ℕ) {z : ℝ}, (2*(X:ℝ))^t ≤ Z → 2 ≤ z → z ≤ logScale X^D →
      ∀ r : RoughPrimeBranch d b, ‖r.scale‖ ≤ A * logScale X →
      (∫ α : Torus, ‖finiteTransform X (r.thinError z Z ⌈C*Real.log (logScale X)⌉₊) α‖^2 ∂haar) ≤
        E * X * logScale X^(-B) := by
  obtain ⟨C,hC,htr⟩ := RoughPrimeBranch.truncation_log_bound d b hb hD hB hA
  obtain ⟨S,hS,hsq⟩ := RoughPrimeBranch.squarefree_log_bound d b ht hB hA
  refine ⟨C,hC,2*((A*((2:ℝ)^b-1))^2+S),by positivity,?_⟩
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (Real.exp 1))
  filter_upwards [hsq, hlarge, eventually_ge_atTop (1:ℕ)] with X hsq hlarge hX
  intro Z z hZ hz hzD r hr
  have hlog := logScale_log_ge hX
  have hL : Real.exp 1 ≤ logScale X := by
    have h := Real.log_le_log (Real.exp_pos _) hlarge
    rw [Real.log_exp] at h
    linarith
  have hneg : ∀ α, finiteTransform X (r.thinError z Z ⌈C*Real.log (logScale X)⌉₊) α =
      -finiteTransform X (fun n ↦ r.truncationError z Z ⌈C*Real.log (logScale X)⌉₊ n + r.squarefreeError Z n) α := by
    simp only [finiteTransform, RoughPrimeBranch.thinError, neg_mul, Finset.sum_neg_distrib, implies_true]
  simp_rw [hneg, norm_neg]
  refine (RoughPrimeBranch.integral_sq_finiteTransform_add_le _ _ _).trans ?_
  have htr' := htr X (Z := (Z:ℝ)) hX hL hlog hz hzD r hr
  have hsq' := hsq Z r hZ hr
  exact (mul_le_mul_of_nonneg_left (add_le_add htr' hsq') (by norm_num)).trans_eq (by ring)

theorem l16_primeStopping (d b : ℕ) (hb : 0 < b) {t D B A : ℝ}
    (ht : 0 < t) (hD : 0 < D) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ X : ℕ in atTop,
      let L := logScale X
      let z := L^D
      let Z := ⌈(2*(X:ℝ))^t⌉₊
      let K := ⌈C*Real.log L⌉₊
      ∀ r : RoughPrimeBranch d b, ‖r.scale‖ ≤ A*L →
        (∀ α : Torus, finiteTransform X (r.originalWeight Z) α =
          finiteTransform X (freePart z K b r.slot (r.coefficient Z)) α +
          (∑ k ∈ rectangleIndices b X z Z, (r.signedRectangle X z Z k).value α) +
          finiteTransform X (r.thinError z Z K) α) ∧
        (∫ α : Torus, ‖finiteTransform X (r.thinError z Z K) α‖^2 ∂haar) ≤ E * X * L^(-B) ∧
        (∫ α : Torus, ‖finiteTransform X (r.originalWeight Z) α‖^2 ∂haar) ≤
          (X:ℝ) * ((A*((2:ℝ)^⌊t⁻¹⌋₊)^d)*L)^2 := by
  obtain ⟨C,hC,E,hE,herr⟩ := l16_thin_error d b hb ht hD.le hB hA
  refine ⟨C,hC,E,hE,?_⟩
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp ((2:ℝ)^(1/D)))
  filter_upwards [herr, hlarge, eventually_ge_atTop (1:ℕ), logScale_power_bound (r := D)
    (e := t) (η := 1) hD.le ht (by norm_num)] with X herr hlarge hX hzmax
  dsimp only
  intro r hr
  let L := logScale X
  let Z := ⌈(2*(X:ℝ))^t⌉₊
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hZ : (2*(X:ℝ))^t ≤ (Z:ℝ) := Nat.le_ceil _
  have hlow : (2:ℝ)^(1/D) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hlarge
    rw [Real.log_exp] at h
    linarith [logScale_log_ge hX]
  have hz1 := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/D)) hlow hD.le
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), div_mul_cancel₀ _ hD.ne', Real.rpow_one] at hz1
  have hz2 : L^D ≤ (Z:ℝ) := (by simpa only [one_mul] using hzmax : L^D ≤ (X:ℝ)^t).trans
    ((Real.rpow_le_rpow hXr.le (by linarith) ht.le).trans hZ)
  refine ⟨l16_stopping_decomposition r X Z _ hz2,herr Z hZ hz1 le_rfl r hr,?_⟩
  refine (r.original_fourier_mass X Z t hX ht hZ).trans (mul_le_mul_of_nonneg_left ?_ hXr.le)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_right_comm A]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

#print axioms l16_stopping_decomposition
#print axioms l16_rectangle_count
#print axioms l16_prefix_bound
#print axioms l16_rectangle_budgets
#print axioms l16_thin_error
#print axioms l16_primeStopping

end
end GoldbachT12.L16
