import GoldbachT12.LogScale
import GoldbachT12.L15.Mixture

/-! Logarithmic budgets for high rows and individual low-row modes. -/

open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def rowThresholdExponent (C : ℝ) := 20 * C + 20
def shortSideExponent (C : ℝ) := 40 * C + 40

theorem inverse_square_threshold {L C σ : ℝ} (hL : 0 < L) (hσ : L^(-C) ≤ σ) :
    (σ^2)⁻¹ ≤ L^(2*C) := by
  have hσ₀ := (Real.rpow_pos_of_pos hL (-C)).trans_le hσ
  have hLC := Real.rpow_pos_of_pos hL C
  have hi : σ⁻¹ ≤ L^C := (inv_le_comm₀ hσ₀ hLC).mpr (by
    rw [← Real.rpow_neg hL.le]; exact hσ)
  rw [← inv_pow, two_mul, Real.rpow_add hL, ← pow_two]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hσ₀.le) hi 2

theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem log_le_logScale {X : ℕ} (hX : 1 ≤ X) : Real.log (X : ℝ) ≤ logScale X := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  rw [logScale, Real.log_mul (by norm_num) hX'.ne']
  linarith [log_two_ge_half]

theorem clog_le_logScale {X n : ℕ} (hX : 1 ≤ X) (hn : 0 < n) (hnX : (n : ℝ) ≤ (X : ℝ)^2) :
    (Nat.clog 2 n : ℝ) + 1 ≤ 6 * logScale X := by
  have hL := logScale_one_le hX
  by_cases h : n ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    push_cast
    linarith
  have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (lt_of_not_ge h)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (2 : ℝ)^(Nat.clog 2 n - 1) < (n : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (lt_of_not_ge h)
  have hl := Real.log_lt_log (by positivity) he
  rw [Real.log_pow, Nat.cast_sub (Nat.succ_le_of_lt hc), Nat.cast_one] at hl
  have hin := Real.log_le_log hn' hnX
  rw [Real.log_pow] at hin
  norm_num at hin
  have hlo : 0 ≤ (Nat.clog 2 n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (Nat.succ_le_of_lt hc))
  nlinarith only [hL, hl, hin, log_le_logScale hX, mul_le_mul_of_nonneg_left log_two_ge_half hlo]

theorem prime_divisor_budget {X : ℕ} (hX : 1 ≤ X) {p : ProbabilityWeight} {P : ℝ}
    (hspan : p.HasSpanAtMost P) (hPX : P ≤ (X : ℝ)^2)
    {A : Finset ℕ} (hA : ∀ n ∈ A, Nat.Prime n) {x y : ℤ}
    (hx : x ∈ p.coeff.support) (hy : y ∈ p.coeff.support) (hxy : x ≠ y) :
    ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) ≤ 4 * logScale X := by
  have h := prime_divisors_of_difference hxy hA
  have hpos : (0 : ℝ) < (x-y).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  have hlog := Real.log_le_log hpos ((support_difference_bound p hspan hx hy).trans hPX)
  rw [Real.log_pow] at hlog
  norm_num at h hlog
  have hk := mul_le_mul_of_nonneg_left log_two_ge_half
    (Nat.cast_nonneg (α := ℝ) (A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card)
  linarith only [h, hlog, hk, log_le_logScale hX]

theorem highRows_log_budget {X : ℕ} (hX : 2 ≤ X) {C K ξ : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ logScale X ^ (-shortSideExponent C))
    {p : ProbabilityWeight} (hspan : p.HasSpanAtMost ((X : ℝ) * logScale X ^ C))
    (hspan' : logScale X ^ C ≤ (X : ℝ))
    (r : PrimeRectangle) (hNX : (r.N : ℝ) ≤ (X : ℝ)^2)
    (hNL : logScale X ^ shortSideExponent C ≤ r.N)
    (hdiag : (r.N : ℝ) * p.squareMass ≤ logScale X ^ (-rowThresholdExponent C) / 4)
    {U : Set Torus} (hU : MeasurableSet U) {φ : Torus → ℝ} (hφ : Integrable φ haar) (hφ₀ : ∀ α, 0 ≤ φ α)
    (ψ : ℕ → Torus → ℝ)
    (hψ : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X →
      Integrable (ψ d) haar ∧ (∀ α, 0 ≤ ψ d α) ∧ (∀ α ∈ U, φ α ≤ ψ d α) ∧
        ∀ w : ℝ, (d : ℝ) / X ≤ w → w ≤ 1 / 2 →
          ∫ α in stepWindow d w, ψ d α ∂haar ≤ (4 * K * X * logScale X ^ C) * (w + ξ)) :
    ∫ α in highRows p r.M r.N r.short (logScale X ^ (-rowThresholdExponent C)) U, φ α ∂haar ≤
      400 * K * X * logScale X ^ (-2 * C - 2) := by
  let L := logScale X
  let D := shortSideExponent C
  let A := rowThresholdExponent C
  let v := L ^ (-A)
  let B := 4 * K * (X : ℝ) * L^C
  have hX1 : 1 ≤ X := by omega
  have hL := logScale_one_le hX1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX1
  have hN : 0 < (r.N : ℝ) := by exact_mod_cast r.N_pos
  have hv : 0 < v := Real.rpow_pos_of_pos hLp _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPN : (X : ℝ) * L^C / ((X : ℝ) * r.N) = L^C / r.N := by field_simp
  have hLC : L ≤ L^C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hC
  have hinv : (r.N : ℝ)⁻¹ ≤ L ^ (-D) := by
    rw [Real.rpow_neg hLp.le]
    exact inv_le_inv₀ hN (Real.rpow_pos_of_pos hLp _) |>.mpr hNL
  have hDgap : C - D ≤ -1 := by dsimp [D, shortSideExponent]; linarith
  have hhalf : L^C / (r.N : ℝ) ≤ 1 / 2 := calc
    _ ≤ L^C * L^(-D) := by rw [div_eq_mul_inv]; gcongr
    _ = L^(C-D) := by rw [← Real.rpow_add hLp, sub_eq_add_neg]
    _ ≤ L^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hDgap
    _ ≤ 1 / 2 := by
      have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
      have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX2
      have hL2 : (2 : ℝ) ≤ L := by
        unfold L logScale
        rw [Real.log_mul (by norm_num) hX'.ne']
        linarith [log_two_ge_half]
      rw [Real.rpow_neg_one, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hL2
  have hP : (X : ℝ) * L^C ≤ (X : ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left hspan' hX'.le]
  have hcharge : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((r.short.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) ≤ 4 * L :=
    fun _ hx _ hy hxy ↦ prime_divisor_budget hX1 hspan hP r.short_prime hx hy hxy
  have h := integrate_highRows hU p r.M_pos r.N_pos r.short r.short_box r.short_prime
    hX' (show 0 ≤ (X : ℝ) * L^C by positivity) hspan hv hdiag
    (by rw [hPN]; exact hhalf) hB hξ (show 0 ≤ 4 * L by positivity) hcharge hφ hφ₀ ψ hψ
  have hcl := clog_le_logScale hX1 r.N_pos hNX
  have hQ : ((Nat.clog 2 r.N : ℝ) + 1) / r.N + 2 * (L^C / r.N) + 2 * ξ ≤ 10 * L^C * L^(-D) := by
    have hh : ((Nat.clog 2 r.N : ℝ) + 1) / r.N ≤ 6 * L^C * L^(-D) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (hcl.trans (by linarith only [hLC])) hinv (inv_nonneg.mpr hN.le) (by positivity)
    have hh' : L^C / (r.N : ℝ) ≤ L^C * L^(-D) := by rw [div_eq_mul_inv]; gcongr
    have hh'' := le_mul_of_one_le_left (Real.rpow_nonneg hLp.le (-D)) (Real.one_le_rpow hL (by linarith : 0 ≤ C))
    linarith only [hh, hh', hξ'.trans hh'']
  refine h.trans ?_
  rw [hPN]
  calc
    _ = (4 * L * B * (4 / 3 : ℝ) / v) *
        (((Nat.clog 2 r.N : ℝ) + 1) / r.N + 2 * (L^C / r.N) + 2 * ξ) := by
      field_simp
      ring
    _ ≤ (4 * L * B * (4 / 3 : ℝ) / v) * (10 * L^C * L^(-D)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (640 / 3 : ℝ) * K * X * L^(2*C + 1 + A - D) := by
      dsimp only [B, v]
      rw [Real.rpow_neg hLp.le, div_inv_eq_mul]
      calc
        _ = (640 / 3 : ℝ) * K * X * (L^C * L^C * L^(1 : ℝ) * L^A * L^(-D)) := by
          rw [Real.rpow_one]; ring
        _ = _ := by
          simp only [← Real.rpow_add hLp, sub_eq_add_neg]
          congr 2
          ring
    _ ≤ 400 * K * X * L^(-2*C-2) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hL _) (by positivity) (by positivity)
      · nlinarith only [mul_nonneg hK hX'.le]
      · dsimp [A, D, rowThresholdExponent, shortSideExponent]
        linarith

#print axioms clog_le_logScale
#print axioms highRows_log_budget

end
end L15
end GoldbachT12
