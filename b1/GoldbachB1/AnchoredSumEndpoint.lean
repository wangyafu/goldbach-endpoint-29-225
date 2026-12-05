import GoldbachB1.FewSumsGap
import GoldbachT12.B1.SumEndpointModel

/-! Use one lower-quarter comparison at each anchor for the four local quarters. -/

open Filter Finset

namespace GoldbachT12.B1

open Endpoint

theorem sumQuarterAnchor_bounds (X : ℕ) (j : Fin 4) :
    X ≤ sumQuarterAnchor X j ∧ sumQuarterAnchor X j ≤ 2 * X := by
  have hj : j.val * X / 4 ≤ X := Nat.div_le_of_le_mul (Nat.mul_le_mul_right X j.isLt.le)
  exact ⟨Nat.le_add_right .., by simpa [sumQuarterAnchor, two_mul] using Nat.add_le_add_left hj X⟩

/-- Passing to a quarter's anchor retains the representation threshold because
its definition depends on the target integer. -/
theorem sumQuarter_subset_zero_anchor {X : ℕ} {b : ℝ} {j : Fin 4} (hX : 32 ≤ X) :
    sumQuarter X b j ⊆ sumQuarter (sumQuarterAnchor X j) b 0 := by
  intro n hn
  obtain ⟨m, hm, hmn⟩ := mem_map.mp (mem_filter.mp hn).1
  change (m : ℤ) = n at hmn
  subst n
  let Y := sumQuarterAnchor X j
  obtain ⟨_, _, hlo, hhi⟩ := sumQuarter_closed_anchor hX hn
  obtain ⟨_, heven, hcount⟩ := mem_filter.mp hm
  have hY : Y ≤ m ∧ m ≤ Y + Y / 4 := ⟨hlo, hhi⟩
  have hquad : 4 * (m - Y) ≤ Y := by
    have h := Nat.div_mul_le_self Y 4
    omega
  have hmY : m ≤ 2 * Y := by omega
  refine mem_filter.mpr ⟨mem_map.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hY.1, hmY⟩, heven, hcount⟩, rfl⟩, ?_⟩
  have hlo' : (Y : ℤ) ≤ m := by exact_mod_cast hY.1
  have hmul : (4 : ℤ) * ((m : ℤ) - Y) ≤ Y := by
    exact_mod_cast hquad
  change 0 * (Y : ℤ) ≤ 4 * ((m : ℤ) - Y) ∧ 4 * ((m : ℤ) - Y) ≤ (0 + 1) * Y
  constructor <;> omega

private theorem logScale_reanchor {X Y : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) :
    logScale X ≤ logScale Y ∧ logScale Y ≤ logScale X + Real.log 2 := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hYr : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hXYr : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hYr' : (Y : ℝ) ≤ 2 * X := by exact_mod_cast hY
  have hlo := Real.log_le_log (show 0 < 2 * (X : ℝ) by positivity)
    (show 2 * (X : ℝ) ≤ 2 * (Y : ℝ) by linarith)
  refine ⟨by unfold logScale; linarith, ?_⟩
  have hlog := Real.log_le_log (show 0 < 2 * (Y : ℝ) by positivity)
    (show 2 * (Y : ℝ) ≤ 2 * (2 * (X : ℝ)) by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 2 * (X : ℝ) ≠ 0)] at hlog
  unfold logScale
  linarith

/-- Reducing the growth-window constant by four makes the window simultaneous
for every anchor between `X` and `2*X`. -/
theorem growthWindow_reanchor {X Y k : ℕ} {c c' : ℝ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X)
    (hL : 2 ≤ logScale X) (hLogL : 1 ≤ Real.log (logScale X))
    (hc : 0 ≤ c) (hc' : c ≤ c') (hc₄ : c ≤ 4) (hk : growthWindow X (c / 4) k) :
    (k : ℝ) ≤ logScale X ∧ growthWindow Y c' k := by
  let L := logScale X
  let L' := logScale Y
  let u := Real.log L
  let u' := Real.log L'
  have hLpos : 0 < L := by dsimp only [L]; linarith
  obtain ⟨hLe, hUpper⟩ := logScale_reanchor hX hXY hY
  have hL'pos : 0 < L' := hLpos.trans_le hLe
  have hu : 0 < u := by change 0 < Real.log (logScale X); linarith
  have huLe : u ≤ u' := Real.log_le_log hLpos hLe
  have hu' : 0 < u' := hu.trans_le huLe
  have hu₁ : 1 ≤ u := hLogL
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLsq : L' ≤ L ^ 2 := by
    change 2 ≤ L at hL
    change L' ≤ L + Real.log 2 at hUpper
    nlinarith only [hUpper, hlog₂, hL, sq_nonneg (L - 1)]
  have huUpper : u' ≤ 2 * u := by
    have h := Real.log_le_log hL'pos hLsq
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu₁
  have hloguLe : Real.log u ≤ Real.log u' := Real.log_le_log hu huLe
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXYr : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hlogX₀ : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXr
  have hlogXY := Real.log_le_log (zero_lt_one.trans_le hXr) hXYr
  have hk₀ : (k : ℝ) * u ^ 2 ≤ (c / 4) * Real.log X * Real.log u :=
    (le_div_iff₀ (sq_pos_of_pos hu)).mp hk
  constructor
  · have hloguSq : Real.log u ≤ u ^ 2 := by
      have h := Real.log_le_sub_one_of_pos hu
      nlinarith only [h, sq_nonneg (u - 1)]
    have hnum : (c / 4) * Real.log X ≤ Real.log X :=
      mul_le_of_le_one_left hlogX₀ (by linarith)
    have hmul := mul_le_mul hnum hloguSq hlogu hlogX₀
    have hlogX : Real.log (X : ℝ) ≤ logScale X := by
      linarith only [L16.logScale_log_ge (show 0 < X by omega)]
    exact (le_of_mul_le_mul_right (hk₀.trans hmul) (sq_pos_of_pos hu)).trans hlogX
  · change (k : ℝ) ≤ c' * Real.log Y * Real.log u' / u' ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos hu')).mpr
    have hsq : u' ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hu'.le huUpper 2
    have hlogY₀ : 0 ≤ Real.log (Y : ℝ) := hlogX₀.trans hlogXY
    calc
      (k : ℝ) * u' ^ 2 ≤ (k : ℝ) * (2 * u) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
      _ = 4 * ((k : ℝ) * u ^ 2) := by ring
      _ ≤ 4 * ((c / 4) * Real.log X * Real.log u) := mul_le_mul_of_nonneg_left hk₀ (by norm_num)
      _ = c * Real.log X * Real.log u := by ring
      _ ≤ c' * Real.log Y * Real.log u' :=
        mul_le_mul (mul_le_mul hc' hlogXY hlogX₀ (hc.trans hc')) hloguLe hlogu
          (mul_nonneg (hc.trans hc') hlogY₀)

/-- The change of scale through a quarter anchor costs one fixed power of
`logScale` and keeps the coefficient `10` of the growing order. -/
theorem energyLower_reanchor {X Y k : ℕ} {t C : ℝ} {A : Finset ℤ}
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 2 * X) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hk : (k : ℝ) ≤ logScale X)
    (hLarge : (2 : ℝ) ^ t * Real.exp ((C + 10) * Real.log 2) ≤ logScale X)
    (hEnergy : energyLower t (C + 10 * (k : ℝ)) Y k A) :
    energyLower t (C + 1 + 10 * (k : ℝ)) X k A := by
  let L := logScale X
  let L' := logScale Y
  let p := C + 10 * (k : ℝ)
  have hL₁ : 1 ≤ L := logScale_one_le hX
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨hLL', hLUpper⟩ := logScale_reanchor hX hXY hY
  have hL' : 0 < L' := hL.trans_le hLL'
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hYr : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYr' : (Y : ℝ) ≤ 2 * X := by exact_mod_cast hY
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hpL : p ≤ (C + 10) * L := by
    dsimp only [p]
    nlinarith only [mul_le_mul_of_nonneg_left hL₁ hC, hk]
  have hdiv : 0 < L' / L := div_pos hL' hL
  have hlog : Real.log (L' / L) ≤ Real.log 2 / L := by
    calc
      _ ≤ L' / L - 1 := Real.log_le_sub_one_of_pos hdiv
      _ = (L' - L) / L := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by change L' ≤ L + Real.log 2 at hLUpper; linarith) hL.le
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : (L' / L) ^ p ≤ Real.exp ((C + 10) * Real.log 2) := by
    rw [Real.rpow_def_of_pos hdiv]
    apply Real.exp_le_exp.mpr
    calc
      _ = p * Real.log (L' / L) := mul_comm _ _
      _ ≤ p * (Real.log 2 / L) := mul_le_mul_of_nonneg_left hlog hp
      _ ≤ ((C + 10) * L) * (Real.log 2 / L) :=
        mul_le_mul_of_nonneg_right hpL (div_nonneg hlog₂ hL.le)
      _ = _ := by field_simp
  have hLpow : L' ^ p ≤ Real.exp ((C + 10) * Real.log 2) * L ^ p := by
    have he : (L' / L) ^ p * L ^ p = L' ^ p := by
      rw [← Real.mul_rpow hdiv.le hL.le, div_mul_cancel₀ _ hL.ne']
    rw [← he]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le _)
  have hXpow : (Y : ℝ) ^ t ≤ (2 : ℝ) ^ t * (X : ℝ) ^ t := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXr.le]
    exact Real.rpow_le_rpow hYr.le hYr' ht
  have hScale : (Y : ℝ) ^ t * L' ^ p ≤ (X : ℝ) ^ t * L ^ (p + 1) := by
    calc
      _ ≤ ((2 : ℝ) ^ t * (X : ℝ) ^ t) * (Real.exp ((C + 10) * Real.log 2) * L ^ p) :=
        mul_le_mul hXpow hLpow (Real.rpow_nonneg hL'.le _) (by positivity)
      _ = ((2 : ℝ) ^ t * Real.exp ((C + 10) * Real.log 2)) * ((X : ℝ) ^ t * L ^ p) := by ring
      _ ≤ L * ((X : ℝ) ^ t * L ^ p) := mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [Real.rpow_add hL p 1, Real.rpow_one]; ring
  have hInv := (inv_le_inv₀ (show 0 < (X : ℝ) ^ t * L ^ (p + 1) by positivity)
    (show 0 < (Y : ℝ) ^ t * L' ^ p by positivity)).mpr hScale
  rw [mul_inv, mul_inv, ← Real.rpow_neg hXr.le, ← Real.rpow_neg hYr.le,
    ← Real.rpow_neg hL.le, ← Real.rpow_neg hL'.le] at hInv
  change (A.card : ℝ) ^ (2 * k) * (Y : ℝ) ^ (-t) * L' ^ (-p) ≤ _ at hEnergy
  have he : C + 1 + 10 * (k : ℝ) = p + 1 := by dsimp only [p]; ring
  unfold energyLower
  rw [he, mul_assoc]
  rw [mul_assoc] at hEnergy
  exact (mul_le_mul_of_nonneg_left hInv (by positivity)).trans hEnergy

/-- The lower quarter, at its own scale, suffices for the original four-window
covering theorem. The final energy exponents retain their prescribed slopes. -/
theorem l23_sum_energy_from_lower_quarter {b c C t : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hLocal : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k →
      ∀ A : Finset ℤ, A.Nonempty → A ⊆ sumQuarter X b 0 → energyLower t (C + 10 * (k : ℝ)) X k A) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c' k →
      ∀ A : Finset ℤ, A.Nonempty →
        (A ⊆ fewSums X b → energyLower t (C + 1 + 11 * (k : ℝ)) X k A) ∧
        (A ⊆ sumQuarter X b 0 → energyLower t (C + 1 + 10 * (k : ℝ)) X k A) := by
  classical
  let c₀ := min c 1
  have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  have hcc : c₀ ≤ c := min_le_left _ _
  have hc₄ : c₀ ≤ 4 := (min_le_right c 1).trans (by norm_num)
  refine ⟨c₀ / 4, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLocal
  have hLog := (Real.tendsto_log_atTop.comp tendsto_logScale).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (max 32 N), tendsto_logScale.eventually_ge_atTop 16,
    tendsto_logScale.eventually_ge_atTop ((2 : ℝ) ^ t * Real.exp ((C + 10) * Real.log 2)),
    hLog] with X hX hL hLarge hLogL
  intro k hk hg A hA
  have hX₃₂ : 32 ≤ X := (le_max_left ..).trans hX
  have hX₁ : 1 ≤ X := by omega
  have hlocal (j : Fin 4) (B : Finset ℤ) (hB : B ⊆ sumQuarter X b j) (hn : B.Nonempty) :
      energyLower t (C + 1 + 10 * (k : ℝ)) X k B := by
    let Y := sumQuarterAnchor X j
    obtain ⟨hXY, hY⟩ := sumQuarterAnchor_bounds X j
    obtain ⟨hkL, hgY⟩ := growthWindow_reanchor hX₁ hXY hY (by linarith) hLogL hc₀.le hcc hc₄ hg
    have hNY : N ≤ Y := (le_max_right 32 N).trans (hX.trans hXY)
    exact energyLower_reanchor hX₁ hXY hY ht hC hkL hLarge
      (hN Y hNY k hk hgY B hn (hB.trans (sumQuarter_subset_zero_anchor hX₃₂)))
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ hlocal 0 A hsub hA⟩
  simpa only [energyLower, neg_add, sub_eq_add_neg] using
    sum_energy_extend (k := k) (C := C + 1) (t := t) hL hsub hA (fun j B hB hn ↦ by
      simpa only [energyLower, neg_add, sub_eq_add_neg] using hlocal j B hB hn)

theorem sum_endpoint_of_lower_quarter_energy {b c C t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hC : 0 ≤ C) (ht : 0 < t)
    (hLocal : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k →
      ∀ A : Finset ℤ, A.Nonempty → A ⊆ sumQuarter X b 0 → energyLower t (C + 10 * (k : ℝ)) X k A) :
    SumEndpoint t := by
  obtain ⟨c', hc', hEnergy⟩ := l23_sum_energy_from_lower_quarter hc hC ht.le hLocal
  exact sum_endpoint_of_energy hb hc' (by linarith : 0 < C + 1) ht hEnergy

#print axioms sumQuarter_subset_zero_anchor
#print axioms growthWindow_reanchor
#print axioms energyLower_reanchor
#print axioms l23_sum_energy_from_lower_quarter
#print axioms sum_endpoint_of_lower_quarter_energy

end GoldbachT12.B1
