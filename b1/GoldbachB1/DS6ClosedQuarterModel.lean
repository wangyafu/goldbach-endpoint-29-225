import Goldbach.DoubleSieve6Gap
import Batteries.Tactic.OpenPrivate
import GoldbachB1.GuardedTensorMean

/-! The DS6 model convolution on the closed lower quarter, including its dyadic endpoint. -/

open Finset Filter Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

open private relative_model_error test_sum_matches_overlap from Goldbach.DoubleSieve6GapProduct

/-- The change of overlap across the lower endpoint is bounded by `2000`.
For sufficiently large scales the closed quarter therefore has the same
linear overlap bound, up to an absolute constant. -/
theorem cutoffOverlap_lower_closed {X N : ℕ} (hX : 60000 ≤ X) (hlo : X ≤ N) (hhi : N ≤ X + X / 4) :
    x X / 6 ≤ cutoffOverlap X N := by
  have hX₀ : 0 < X := by omega
  have hx : (60000 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  by_cases hlt : X < N
  · exact (show x X / 6 ≤ x X / 5 by linarith).trans (cutoffOverlap_lower (by omega) hlt hhi)
  have he : N = X := by omega
  subst N
  have hNext : x X / 5 ≤ cutoffOverlap X (X + 1) :=
    cutoffOverlap_lower (by omega) (by omega) (by omega)
  have hDifference : cutoffOverlap X (X + 1) - cutoffOverlap X X ≤ 2000 := by
    unfold cutoffOverlap
    rw [← sum_sub_distrib]
    have hPoint (j : ℕ) :
        commonCutoff .left X j * commonCutoff .right X (X + 1 - j) -
          commonCutoff .left X j * commonCutoff .right X (X - j) ≤ 1000 / x X := by
      by_cases hj : j ≤ X
      · rw [← mul_sub, show X + 1 - j = (X - j) + 1 by omega]
        refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cutoff_succ_bound .right hX₀ _))
          (cutoff_nonneg .left X j)).trans ?_
        exact mul_le_of_le_one_left (by positivity) (cutoff_le_one .left X j)
      · simp only [show X + 1 - j = 0 by omega, show X - j = 0 by omega, sub_self]
        positivity
    calc
      _ ≤ ∑ _j ∈ Icc 1 (Y X), 1000 / x X := sum_le_sum fun j _ ↦ hPoint j
      _ = 2000 := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Y, x, Nat.cast_mul,
          Nat.cast_ofNat]
        have hx₀ : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp <;> norm_num
  linarith only [hx, hDifference, hNext]

/-- The product estimate needs evenness and the convolution range. The
representation count plays no role in its model term. -/
theorem ramped_model_product_even (H : DirichletLZerosOnLine) (b : Branch) (p : SRParams)
    (hp : srNu p = 1 / 30) {t : ℝ} (ht : 1 / 8 < t) (M : ModelInput b t)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 0 < N → N ≤ Y X → Even N →
      |b.modelValue p X N - singularTrunc (srR₀ X p) N *
        (M.mean * M.boxedMean * cutoffOverlap X N)| ≤
          singularTrunc (srR₀ X p) N * (η * x X) + η * x X := by
  obtain ⟨Xc, hXc, hc⟩ := relative_model_error H b p hp ht M.decomposed_eq M.classes M.regular η hη
  obtain ⟨Xm, _, hm⟩ := ramped_signed_mean b.slot M.subinterval M.regular (η / 2) (by positivity)
  let δ := η / (4 * (|M.mean| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Xv, _, hv⟩ := M.uniform δ hδ
  have htPow : 0 < srNu p := by rw [hp]; norm_num
  obtain ⟨Xr, _, hr⟩ := ps_log_budget_of 2 (srNu p) 0 htPow
  filter_upwards [eventually_ge_atTop Xc, eventually_ge_atTop Xm, eventually_ge_atTop Xv,
    eventually_ge_atTop Xr, eventually_ge_atTop (1 : ℕ)] with X hxc hxm hxv hxr hX
  intro N hN hNY hEven
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let T := Ioc 0 (Y X)
  let F (j : ℕ) := rampedTest b.slot b.profile X N j
  let G (j : ℕ) := rampedTest b.slot (commonCutoff b.slot.other) X N j
  have hDiff (j : ℕ) : |F j - M.boxedMean * G j| ≤ δ := by
    by_cases hj : j < N
    · have hNj : N - j ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [F, G, rampedTest, DS5Plan.reflectedProfile, hj, if_true]
      rw [mul_left_comm M.boxedMean, ← mul_sub, abs_mul, abs_of_nonneg (cutoff_nonneg b.slot X j)]
      exact (mul_le_mul_of_nonneg_left (hv X hxv _ hNj) (cutoff_nonneg b.slot X j)).trans
        (mul_le_of_le_one_left hδ.le (cutoff_le_one b.slot X j))
    · simp [F, G, rampedTest, DS5Plan.reflectedProfile, hj, hδ.le]
  have hApprox : |(∑ j ∈ T, F j) - M.boxedMean * ∑ j ∈ T, G j| ≤ 2 * x X * δ := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ hDiff j).trans_eq ?_)
    simp [T, Y, x, Nat.card_Ioc, nsmul_eq_mul]
  have hCoeff : |M.mean * ((∑ j ∈ T, F j) - M.boxedMean * ∑ j ∈ T, G j)| ≤ (η / 2) * x X := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hApprox (abs_nonneg _)).trans ?_
    have hδ' : 4 * (|M.mean| + 1) * δ = η := by dsimp [δ]; field_simp
    nlinarith only [hδ', mul_nonneg hx.le hδ.le, congrArg (fun y : ℝ ↦ y * x X) hδ']
  have hMain : |(∑ j ∈ T, M.sharp X j * F j) - M.mean * M.boxedMean * cutoffOverlap X N| ≤ η * x X := by
    have hO : ∑ j ∈ T, G j = cutoffOverlap X N := test_sum_matches_overlap b.slot (by omega) hNY
    rw [← hO]
    let A := ∑ j ∈ T, M.sharp X j * F j
    let B := M.mean * ∑ j ∈ T, F j
    let C := M.mean * M.boxedMean * ∑ j ∈ T, G j
    change |A - C| ≤ _
    have hAB : |A - B| ≤ η / 2 * x X := hm X hxm N hNY
    have hBC : |B - C| ≤ η / 2 * x X := by
      have he : B - C = M.mean * ((∑ j ∈ T, F j) - M.boxedMean * ∑ j ∈ T, G j) := by dsimp [B, C]; ring
      rw [he]
      exact hCoeff
    exact ((abs_sub_le A B C).trans (add_le_add hAB hBC)).trans_eq (by ring)
  let R := srR₀ X p
  let S := singularTrunc R N
  have hR : 2 ≤ R := Nat.le_floor (by simpa [R, srR₀] using hr X hxr)
  have hS : 1 ≤ S := singularTrunc_ge_one hR hEven hN
  let C := M.mean * M.boxedMean * cutoffOverlap X N
  let Q := ∑ j ∈ T, M.sharp X j * F j
  have hC : |b.modelValue p X N - S * Q| ≤ η * x X := hc X hxc N (by omega) hNY
  calc
    _ ≤ |b.modelValue p X N - S * Q| + |S * Q - S * C| := abs_sub_le _ _ _
    _ ≤ η * x X + S * (η * x X) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans hS)]
      exact add_le_add hC (mul_le_mul_of_nonneg_left hMain (zero_le_one.trans hS))
    _ = _ := add_comm _ _

/-- A common positive signed model mean forces a model lower bound on every
even integer of the closed lower quarter. -/
theorem modelLowerBound_closedQuarter {ι : Type} [Fintype ι] (H : DirichletLZerosOnLine)
    (B : ι → Branch) (p : SRParams) (hp : srNu p = 1 / 30) {t margin : ℝ}
    (ht : 1 / 8 < t) (hm : 0 < margin) (M : ∀ i, ModelInput (B i) t)
    (hNet : margin ≤ ∑ i, (B i).coefficient * ((M i).mean * (M i).boxedMean)) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, Even n → X ≤ n → n ≤ X + X / 4 →
      margin / 10 * x X ≤ ∑ i, (B i).coefficient * (B i).modelValue p X n := by
  let total := ∑ i, |(B i).coefficient|
  let η := margin / (40 * (total + 1))
  have htotal : 0 ≤ total := sum_nonneg fun i _ ↦ abs_nonneg _
  have hη : 0 < η := by positivity
  have hAll := Filter.eventually_all.mpr (fun i ↦ ramped_model_product_even H (B i) p hp ht (M i) hη)
  obtain ⟨Xr, _, hr⟩ := ps_log_budget_of 2 (srNu p) 0 (by rw [hp]; norm_num)
  filter_upwards [hAll, eventually_ge_atTop Xr, eventually_ge_atTop (60000 : ℕ)] with X hProduct hXr hX
  intro n hEven hlo hhi
  have hn : 0 < n := by omega
  have hNY : n ≤ Y X := by unfold Y; omega
  let R := srR₀ X p
  let S := singularTrunc R n
  let U := cutoffOverlap X n
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hR : 2 ≤ R := Nat.le_floor (by simpa [R, srR₀] using hr X hXr)
  have hS : 1 ≤ S := singularTrunc_ge_one hR hEven hn
  have hU : x X / 6 ≤ U := cutoffOverlap_lower_closed hX hlo hhi
  exact signed_model_sum_lower (fun i ↦ (B i).coefficient) (fun i ↦ (M i).mean * (M i).boxedMean)
    (fun i ↦ (B i).modelValue p X n) hx hS hU hm hNet (fun i ↦ hProduct i n hn hNY hEven)

#print axioms cutoffOverlap_lower_closed
#print axioms ramped_model_product_even
#print axioms modelLowerBound_closedQuarter

end

end GoldbachT12.B1
