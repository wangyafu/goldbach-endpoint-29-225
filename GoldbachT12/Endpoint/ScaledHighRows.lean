import GoldbachT12.L15.ScaleBudgets

/-! The L15 high-row estimate with the L23 threshold `σ² L⁻ᴬ`. -/

open MeasureTheory

namespace GoldbachT12.L15

noncomputable section

theorem highRows_scaled_budget {X : ℕ} (hX : 2 ≤ X) {C K ξ q : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hξ' : q⁻¹ * ξ ≤ logScale X ^ (-shortSideExponent C))
    {p : ProbabilityWeight} (hspan : p.HasSpanAtMost ((X:ℝ)*logScale X^C)) (hspan' : logScale X^C ≤ (X:ℝ))
    (r : PrimeRectangle) (hNX : (r.N:ℝ) ≤ (X:ℝ)^2)
    (hNL : q⁻¹ / (r.N:ℝ) ≤ logScale X^(-shortSideExponent C))
    (hdiag : (r.N:ℝ)*p.squareMass ≤ q*logScale X^(-rowThresholdExponent C)/4)
    {U : Set Torus} (hU : MeasurableSet U) {φ : Torus → ℝ} (hφ : Integrable φ haar) (hφ₀ : ∀ α, 0 ≤ φ α)
    (ψ : ℕ → Torus → ℝ)
    (hψ : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ X →
      Integrable (ψ d) haar ∧ (∀ α, 0 ≤ ψ d α) ∧ (∀ α ∈ U, φ α ≤ ψ d α) ∧
        ∀ w : ℝ, (d:ℝ)/X ≤ w → w ≤ 1/2 →
          ∫ α in stepWindow d w, ψ d α ∂haar ≤ (4*K*X*logScale X^C)*(w+ξ)) :
    ∫ α in highRows p r.M r.N r.short (q*logScale X^(-rowThresholdExponent C)) U, φ α ∂haar ≤
      400*K*X*logScale X^(-2*C-2) := by
  let L := logScale X
  let D := shortSideExponent C
  let A := rowThresholdExponent C
  let v := q*L^(-A)
  let B := 4*K*(X:ℝ)*L^C
  let s := q⁻¹
  have hX1 : 1 ≤ X := by omega
  have hL := logScale_one_le hX1
  have hLp := zero_lt_one.trans_le hL
  have hXp : (0:ℝ) < X := by exact_mod_cast hX1
  have hN : (0:ℝ) < r.N := by exact_mod_cast r.N_pos
  have hv : 0 < v := mul_pos hq (Real.rpow_pos_of_pos hLp _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : 0 ≤ s := by positivity
  have hs1 : 1 ≤ s := (one_le_inv₀ hq).mpr hq₁
  have hspanX : (X:ℝ)*L^C ≤ (X:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left hspan' hXp.le]
  have hPN : (X:ℝ)*L^C/((X:ℝ)*r.N) = L^C / r.N := by field_simp
  have hLC : L ≤ L^C := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hC
  have hdiv : (r.N:ℝ)⁻¹ ≤ L^(-D) := by
    have hh : 1 / (r.N:ℝ) ≤ s / r.N := div_le_div_of_nonneg_right hs1 hN.le
    exact (by simpa only [one_div] using hh : (r.N:ℝ)⁻¹ ≤ s/r.N).trans hNL
  have hhalf : L^C / (r.N:ℝ) ≤ 1/2 := calc
    _ ≤ L^C*L^(-D) := by rw [div_eq_mul_inv]; gcongr
    _ = L^(C-D) := by rw [← Real.rpow_add hLp, sub_eq_add_neg]
    _ ≤ L^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by dsimp [D, shortSideExponent]; linarith)
    _ ≤ _ := by
      have hX2 : (2:ℝ) ≤ X := by exact_mod_cast hX
      have hlog := Real.log_le_log (show 0 < (2:ℝ) by norm_num) hX2
      have hL2 : (2:ℝ) ≤ L := by
        unfold L logScale
        rw [Real.log_mul (by norm_num) hXp.ne']
        linarith [log_two_ge_half]
      rw [Real.rpow_neg_one, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hL2
  have hcharge : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((r.short.filter (fun n : ℕ ↦ (n:ℤ) ∣ x-y)).card:ℝ) ≤ 4*L := fun _ hx _ hy hxy ↦
    prime_divisor_budget hX1 hspan hspanX r.short_prime hx hy hxy
  have h := integrate_highRows hU p r.M_pos r.N_pos r.short r.short_box r.short_prime
    hXp (show 0 ≤ (X:ℝ)*L^C by positivity) hspan hv hdiag
    (by rw [hPN]; exact hhalf) hB hξ (show 0 ≤ 4*L by positivity) hcharge hφ hφ₀ ψ hψ
  have hcl := clog_le_logScale hX1 r.N_pos hNX
  have hscaled : s * (((Nat.clog 2 r.N:ℝ)+1)/(r.N:ℝ) + 2*(L^C/(r.N:ℝ))+2*ξ) ≤ 10*L^C*L^(-D) := by
    have hcl' : (Nat.clog 2 r.N:ℝ)+1 ≤ 6*L^C := hcl.trans (by linarith only [hLC])
    have h₀ := mul_le_mul hNL hcl' (by positivity) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hNL (show 0 ≤ L^C by positivity)
    have h₂ := hξ'.trans (le_mul_of_one_le_left (Real.rpow_nonneg hLp.le (-D))
      (Real.one_le_rpow hL (by linarith : 0 ≤ C)))
    change (s/(r.N:ℝ))*((Nat.clog 2 r.N:ℝ)+1) ≤ _ at h₀
    change (s/(r.N:ℝ))*L^C ≤ _ at h₁
    change s*ξ ≤ _ at h₂
    simp only [div_eq_mul_inv, mul_add] at h₀ h₁ ⊢
    nlinarith only [h₀,h₁,h₂]
  refine h.trans ?_
  rw [hPN]
  calc
    _ = (4*L*B*(4/3:ℝ)/L^(-A)) *
        (s*(((Nat.clog 2 r.N:ℝ)+1)/(r.N:ℝ)+2*(L^C/(r.N:ℝ))+2*ξ)) := by
      dsimp only [s,v]
      field_simp
      ring
    _ ≤ (4*L*B*(4/3:ℝ)/L^(-A))*(10*L^C*L^(-D)) := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (640/3:ℝ)*K*X*L^(2*C+1+A-D) := by
      dsimp only [B]
      rw [Real.rpow_neg hLp.le, div_inv_eq_mul]
      calc
        _ = (640/3:ℝ)*K*X*(L^C*L^C*L^(1:ℝ)*L^A*L^(-D)) := by rw [Real.rpow_one]; ring
        _ = _ := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hL _) (by positivity) (by positivity)
      · nlinarith only [mul_nonneg hK hXp.le]
      · dsimp [A,D,rowThresholdExponent,shortSideExponent]; linarith

#print axioms highRows_scaled_budget

end
end GoldbachT12.L15
