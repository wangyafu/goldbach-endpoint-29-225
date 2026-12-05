import GoldbachT12.L22_ProductTruncation

/-! The common growth window for the spectral threshold and the product sieve. -/

open Filter

namespace GoldbachT12.Endpoint

noncomputable section

def growthWindow (X : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  (k:ℝ) ≤ c * Real.log X * Real.log (Real.log (logScale X)) / (Real.log (logScale X))^2

theorem tendsto_logScale : Tendsto (fun X : ℕ ↦ logScale X) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp R),
    eventually_ge_atTop (1:ℕ)] with X hX hX'
  have h := Real.log_le_log (Real.exp_pos _) hX
  rw [Real.log_exp] at h
  linarith [L16.logScale_log_ge hX']

theorem growth_parameters {D c₀ ε : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, growthWindow X c k →
      let L := logScale X
      let σ := (L^(-5:ℝ))^k
      let z := L^D * (σ^2)⁻¹
      (k:ℝ) ≤ L ∧ 0 < σ ∧ σ ≤ 1 ∧ (σ^2)⁻¹ ≤ (X:ℝ)^ε ∧ 2 ≤ z ∧
      Real.log z ≤ c₀ * Real.log X * Real.log (Real.log L) / Real.log L := by
  let c := min 1 (c₀/20)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c,hc,?_⟩
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc20 : c ≤ c₀/20 := min_le_right _ _
  have ht : Tendsto (fun X : ℕ ↦ Real.log (logScale X)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_logScale
  have hlo : ∀ᶠ X : ℕ in atTop, Real.exp 1 ≤ Real.log (logScale X) := ht.eventually_ge_atTop _
  have hloglog : ∀ᶠ X : ℕ in atTop,
      ‖Real.log (Real.log (logScale X))‖ ≤ (ε/(10*c)) * ‖Real.log (logScale X)‖ :=
    ht.eventually ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
      (show 0 < ε/(10*c) by positivity) |>.mono
      (fun _ h ↦ by simpa only [Real.rpow_one] using h))
  have hlog2 : ∀ᶠ X : ℕ in atTop,
      ‖Real.log (logScale X) ^ (2:ℝ)‖ ≤ (c₀/(4*D)) * ‖logScale X‖ :=
    tendsto_logScale.eventually ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
      (show 0 < c₀/(4*D) by positivity) |>.mono
      (fun _ h ↦ by simpa only [Real.rpow_one] using h))
  have hzLarge := tendsto_logScale.eventually_ge_atTop ((2:ℝ)^(1/D))
  have hxLarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)
  filter_upwards [hlo,hloglog,hlog2,hzLarge,hxLarge,eventually_ge_atTop (1:ℕ)] with X hlo hloglog hlog2 hzLarge hxLarge hx
  intro k hk
  let L := logScale X
  let σ := (L^(-5:ℝ))^k
  let z := L^D*(σ^2)⁻¹
  have hL1 := logScale_one_le hx
  have hLp := zero_lt_one.trans_le hL1
  have hXpos : (0:ℝ) < X := by exact_mod_cast hx
  have hlogX : 2 ≤ Real.log X := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxLarge
  have hu : 1 ≤ Real.log L := (Real.one_le_exp (by norm_num)).trans hlo
  have hlogL : 0 < Real.log L := by linarith
  have hv : 1 ≤ Real.log (Real.log L) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  have hV : Real.log (Real.log L) ≤ Real.log L := by linarith [Real.log_le_sub_one_of_pos hlogL]
  have hLs : L ≤ 2*Real.log X := by
    unfold L logScale
    rw [Real.log_mul (by norm_num) hXpos.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hk' : (k:ℝ)*(Real.log L)^2 ≤ c * Real.log X * Real.log (Real.log L) :=
    (le_div_iff₀ (sq_pos_of_pos hlogL)).1 hk
  have hkL : (k:ℝ) ≤ L := by
    have hV₂ : Real.log (Real.log L) ≤ (Real.log L)^2 := hV.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hu hlogL.le])
    have h := (mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by linarith : 0 ≤ Real.log X))
      hV₂ (by linarith : 0 ≤ Real.log (Real.log L))
      (by positivity : 0 ≤ 1*Real.log X))
    rw [one_mul] at h
    have hkX : (k:ℝ) ≤ Real.log X := le_of_mul_le_mul_right (hk'.trans h) (sq_pos_of_pos hlogL)
    exact hkX.trans (by linarith [L16.logScale_log_ge hx])
  have hs : 0 < σ := pow_pos (Real.rpow_pos_of_pos hLp _) _
  have hs1 : σ ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hLp.le _) (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  have hinv : (σ^2)⁻¹ = L^(10*(k:ℝ)) := by
    dsimp only [σ]
    rw [← Real.rpow_natCast (L^(-5:ℝ)) k, ← Real.rpow_mul hLp.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hLp.le, ← Real.rpow_neg hLp.le]
    congr 1
    push_cast
    ring
  have hzexp : z = L^(D+10*(k:ℝ)) := by dsimp only [z]; rw [hinv, Real.rpow_add hLp]
  have hz2 : 2 ≤ z := by
    rw [hzexp]
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/D)) hzLarge hD.le
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), div_mul_cancel₀ _ hD.ne', Real.rpow_one] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  refine ⟨hkL,hs,hs1,?_,hz2,?_⟩
  · rw [hinv, Real.rpow_def_of_pos hLp, Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hθ : 10*c*Real.log (Real.log L) ≤ ε*Real.log L := by
      rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (Real.log L)), Real.norm_of_nonneg hlogL.le] at hloglog
      have h := mul_le_mul_of_nonneg_left hloglog (show 0 ≤ 10*c by positivity)
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 10*c ≠ 0)] at h
      exact h
    have h := mul_le_mul_of_nonneg_right hθ (show 0 ≤ Real.log (X:ℝ) by linarith)
    apply le_of_mul_le_mul_right _ hlogL
    nlinarith only [h, hk']
  · change Real.log z ≤ c₀*Real.log X*Real.log (Real.log L)/Real.log L
    rw [hzexp, Real.log_rpow hLp, le_div_iff₀ hlogL]
    have hθ : D*(Real.log L)^2 ≤ (c₀/2)*Real.log X * Real.log (Real.log L) := by
      rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hLp.le] at hlog2
      have h := mul_le_mul_of_nonneg_left hlog2 hD.le
      have hscale := mul_le_mul_of_nonneg_left hLs (show 0 ≤ c₀/4 by positivity)
      have hpos : 0 ≤ (c₀/2)*Real.log (X:ℝ) := mul_nonneg (by positivity) (by linarith)
      have hV' := mul_le_mul_of_nonneg_left hv hpos
      have hh : D * (c₀/(4*D) * L) = c₀/4*L := by field_simp
      rw [hh] at h
      linarith only [h,hscale,hV']
    have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc20 (by linarith : 0 ≤ Real.log X))
      (by linarith : 0 ≤ Real.log (Real.log L))
    nlinarith only [hk', hθ, hC]

#print axioms growth_parameters

theorem fixed_growthWindow {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, growthWindow X c k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hb : ∀ᶠ X : ℕ in atTop,
      ‖Real.log (logScale X)^(2:ℝ)‖ ≤ (c/(2*(k:ℝ)))*‖logScale X‖ :=
    tendsto_logScale.eventually ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
      (show 0 < c/(2*(k:ℝ)) by positivity) |>.mono (fun _ h ↦ by simpa only [Real.rpow_one] using h))
  have hlo := (Real.tendsto_log_atTop.comp tendsto_logScale).eventually_ge_atTop (Real.exp 1)
  have hlarge := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)
  filter_upwards [hb,hlo,hlarge,eventually_ge_atTop (1:ℕ)] with X h hL hlarge hX
  let L := logScale X
  change Real.exp 1 ≤ Real.log L at hL
  have hLp := zero_lt_one.trans_le (logScale_one_le hX)
  have hlogL := (Real.exp_pos _).trans_le hL
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hlogX : 2 ≤ Real.log X := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
  have hLs : L ≤ 2*Real.log X := by
    unfold L logScale
    rw [Real.log_mul (by norm_num) hX0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hloglog : 1 ≤ Real.log (Real.log L) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hLp.le] at h
  have h₁ := mul_le_mul_of_nonneg_left h hk'.le
  have he : (k:ℝ)*(c/(2*(k:ℝ))*L) = (c/2)*L := by field_simp
  rw [he] at h₁
  apply (le_div_iff₀ (sq_pos_of_pos hlogL)).2
  refine h₁.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left hLs (show 0 ≤ c/2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hloglog (show 0 ≤ c*Real.log (X:ℝ) by
    apply mul_nonneg hc.le; linarith)
  nlinarith only [h₂,h₃]

#print axioms fixed_growthWindow

end
end GoldbachT12.Endpoint
