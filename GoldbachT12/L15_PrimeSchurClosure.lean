import GoldbachT12.L15.OuterArcs
import GoldbachT12.Endpoint.ScaledHighRows
import Mathlib.Tactic.FinCases

/-! L15, part 1: the logarithmic prime-short-side closure, uniform in the input weights. -/

open Filter MeasureTheory
open scoped BigOperators

namespace GoldbachT12
namespace L15

noncomputable section

/-- The analytic and rectangular data shared by the fixed and growing thresholds. -/
structure PrimeSchurCore (ι : Type*) (X : ℕ) (C K ρ ν θ δ e : ℝ) where
  chart : WideFareyChart X
  p : ProbabilityWeight
  σ : ℝ
  σ_max : σ ≤ 1
  span : p.HasSpanAtMost ((X : ℝ) * logScale X ^ C)
  mass : p.squareMass ≤ (X : ℝ)^(-ν)
  F : Torus → ℂ
  Fd : ℕ → Torus → ℂ
  W : Torus → ℂ
  E : Torus → ℂ
  F_measurable : Measurable F
  F_lp : MemLp F 2 haar
  W_lp : MemLp W 2 haar
  Fd_lp : ∀ d : ℕ, 0 < d → d ≤ X → MemLp (Fd d) 2 haar
  total_square : squareIntegral Set.univ F + squareIntegral Set.univ W ≤ K * X * logScale X ^ C
  low_square : squareIntegral {α | chart.toFareyChart.height α < (X : ℝ)^ρ} F ≤ K * (X : ℝ)^(1-δ)
  envelope : ∀ d : ℕ, 0 < d → d ≤ X → ∀ α, (X : ℝ)^ρ ≤ chart.toFareyChart.height α →
    ‖F α - Fd d α‖ ≤ amplitudeEnvelope chart.toFareyChart K e α
  windows : ∀ d : ℕ, 0 < d → d ≤ X → ∀ w : ℝ, (d : ℝ) / X ≤ w → w ≤ 1 / 2 →
    squareIntegral (stepWindow d w) (Fd d) ≤ K * X * logScale X ^ C * (w + (X : ℝ)^(-θ))
  thin_square : squareIntegral (S' p σ ρ chart.toFareyChart) E ≤ K * X * logScale X ^ (-C-4)
  indices : Finset ι
  rectangles : ι → PrimeRectangle
  decompose : ∀ α, W α = E α + ∑ i ∈ indices, (rectangles i).value α
  count : (indices.card : ℝ) ≤ K * logScale X ^ C
  rectangle_size : ∀ i ∈ indices, ((rectangles i).M : ℝ) * (rectangles i).N ≤ K * X
  mode_mass : ∀ i ∈ indices, ∑ m ∈ (rectangles i).modes, ‖(rectangles i).coefficient m‖ ≤ logScale X ^ C
  long_mass : ∀ i ∈ indices, ∀ m ∈ (rectangles i).modes,
    ∑ u ∈ Finset.range (rectangles i).M, ‖(rectangles i).longWeight m ((rectangles i).M + u)‖^2 ≤
      (rectangles i).M * (logScale X ^ C)^2
  short_bound : ∀ i ∈ indices, ∀ m ∈ (rectangles i).modes, ∀ n ∈ (rectangles i).short,
    ‖(rectangles i).shortWeight m n‖ ≤ logScale X ^ C
  Y : ℝ

/-- The prime-short-side case with a logarithmic lower bound on `σ`. -/
structure PrimeSchurData (ι : Type*) (X : ℕ) (C K ρ ν θ δ e : ℝ) extends PrimeSchurCore ι X C K ρ ν θ δ e where
  σ_min : logScale X ^ (-C) ≤ σ
  short_scales : ∀ i ∈ indices, logScale X ^ shortSideExponent C ≤ (rectangles i).N ∧ (rectangles i).N ≤ Y
  diagonal_mass : p.squareMass ≤ (4 * Y * logScale X ^ rowThresholdExponent C)⁻¹

/-- `rowScale` multiplies the logarithmic row cutoff. L23 uses `rowScale = σ²`. -/
structure ScaledPrimeSchurData (ι : Type*) (X : ℕ) (C K ρ ν θ δ e s : ℝ)
    extends PrimeSchurCore ι X C K ρ ν θ δ e where
  σ_pos : 0 < σ
  σ_inv : (σ^2)⁻¹ ≤ logScale X^(2*C) * (X:ℝ)^s
  rowScale : ℝ
  rowScale_pos : 0 < rowScale
  rowScale_le_one : rowScale ≤ 1
  rowScale_inv : rowScale⁻¹ ≤ (X:ℝ)^s
  low_factor : (σ^2)⁻¹ * rowScale ≤ logScale X^(2*C)
  short_scales : ∀ i ∈ indices,
    rowScale⁻¹ * logScale X ^ shortSideExponent C ≤ (rectangles i).N ∧ (rectangles i).N ≤ Y
  diagonal_mass : p.squareMass ≤ rowScale * (4 * Y * logScale X ^ rowThresholdExponent C)⁻¹

private theorem neg_rpow_le_of_log {L X a b : ℝ} (hL : 0 < L) (hX : 0 < X) (h : L^a ≤ X^b) :
    X^(-b) ≤ L^(-a) := by
  rw [Real.rpow_neg hL.le, Real.rpow_neg hX.le]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hL _)).mpr h

/-- The L15 mixed-integral closure with the scaled row threshold used in L23. -/
theorem l15_scaledPrimeSchurClosure (ι : Type*) {C K ρ ν θ δ e s : ℝ}
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hθ : s < θ) (hδ : 0 < δ)
    (heρ : 2 * e + s < ρ) (heν : 2 * e + s < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ScaledPrimeSchurData ι X C K ρ ν θ δ e s,
      mixedIntegral (S d.p d.σ) d.F d.W ≤ B * (X : ℝ) / logScale X := by
  let ε := (min ρ ν - (2*e+s)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr (lt_min heρ heν)) (by norm_num)
  have hε₁ : 2 * e + s + 4 * ε ≤ ρ := by dsimp [ε]; linarith [min_le_left ρ ν]
  have hε₂ : 2 * e + s + 2 * ε ≤ ν := by dsimp [ε] at hε ⊢; linarith [min_le_right ρ ν]
  obtain ⟨D₀, hD₀, hdiv⟩ := divisor_count_subpower ε hε
  refine ⟨100 * K^2 * (1+D₀), by positivity, ?_⟩
  have hKX : ∀ᶠ X : ℕ in atTop, K ≤ (X : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop (3 : ℕ), hKX,
    logScale_power_bound (r := C) (e := 1) (η := 1) (by linarith) (by norm_num) (by norm_num),
    logScale_power_bound (r := shortSideExponent C) (e := θ-s) (η := 1)
      (by unfold shortSideExponent; linarith) (sub_pos.mpr hθ) (by norm_num),
    logScale_power_bound (r := C+2) (e := δ) (η := 1) (by linarith) hδ (by norm_num),
    logScale_power_bound (r := 3*C+4) (e := 2*ε) (η := 1)
      (by linarith) (by positivity) (by norm_num)] with X hX hKX hpoly hθpow hδpow hεpow
  intro d
  let L := logScale X
  let Z := (X : ℝ) / L
  let A := rowThresholdExponent C
  let v := d.rowScale * L^(-A)
  let c := d.chart.toFareyChart
  let V₀ := {α | c.height α < (X : ℝ)^ρ}
  let S₁ := S' d.p d.σ ρ c
  let U := usefulSpectrum d.p d.σ ρ K e c d.F
  let V₁ := S₁ \ U
  have hX1 : 1 ≤ X := by omega
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXp : 0 < (X : ℝ) := zero_lt_one.trans_le hXr
  have hL1 := logScale_one_le hX1
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hq₀ : 0 ≤ d.rowScale := d.rowScale_pos.le
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hv : 0 < v := mul_pos d.rowScale_pos (Real.rpow_pos_of_pos hLp _)
  have hσ := d.σ_pos
  have hσpow := d.low_factor
  have hLpoly : L^C ≤ (X : ℝ) := by simpa only [one_mul, Real.rpow_one] using hpoly
  have hθdecay : d.rowScale⁻¹ * (X : ℝ)^(-θ) ≤ L^(-shortSideExponent C) := by
    have hh := mul_le_mul_of_nonneg_right d.rowScale_inv (Real.rpow_nonneg hXp.le (-θ))
    rw [← Real.rpow_add hXp, show s + -θ = -(θ-s) by ring] at hh
    exact hh.trans (neg_rpow_le_of_log hLp hXp (by simpa only [one_mul] using hθpow))
  have hδdecay : (X : ℝ)^(-δ) ≤ L^(-C-2) := by
    rw [show -C-2 = -(C+2) by ring]
    exact neg_rpow_le_of_log hLp hXp (by simpa only [one_mul] using hδpow)
  have hU : MeasurableSet U := usefulSpectrum_measurable _ _ _ _ _ _ d.F_measurable
  have hS₁ : MeasurableSet S₁ := measurableSet_upper_spectrum _ _ _ _
  have hV₀ : MeasurableSet V₀ := measurableSet_lt (farey_height_measurable c) measurable_const
  have hV₁ : MeasurableSet V₁ := hS₁.diff hU
  have hFU (V : Set Torus) : squareIntegral V d.F ≤ K * X * L^C :=
    (squareIntegral_mono d.F_lp (Set.subset_univ V)).trans
      ((le_add_of_nonneg_right (squareIntegral_nonneg Set.univ d.W)).trans d.total_square)
  have hWU (V : Set Torus) : squareIntegral V d.W ≤ K * X * L^C :=
    (squareIntegral_mono d.W_lp (Set.subset_univ V)).trans
      ((le_add_of_nonneg_left (squareIntegral_nonneg Set.univ d.F)).trans d.total_square)
  have hE : MemLp d.E 2 haar := by
    have hcont : Continuous (fun α ↦ ∑ i ∈ d.indices, (d.rectangles i).value α) :=
      continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun m _ ↦ continuous_const.mul
        (continuous_rectangle_mode (d.rectangles i) m)))
    have hi := d.W_lp.sub (hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    apply hi.ae_eq
    exact Eventually.of_forall fun α ↦ by simp [d.decompose α]
  have hEUp : squareIntegral U d.E ≤ K * X * L^(-C-4) :=
    (squareIntegral_mono hE Set.inter_subset_left).trans d.thin_square
  have hlogprod : L^C * L^(-C-2) = L⁻¹^2 := by
    rw [← Real.rpow_add hLp, show C + (-C-2) = -(2 : ℝ) by ring, Real.rpow_neg hLp.le, Real.rpow_two, inv_pow]
  have hlow : mixedIntegral V₀ d.F d.W ≤ K * Z := by
    have hφ : squareIntegral V₀ d.F ≤ K * X * L^(-C-2) := by
      refine d.low_square.trans ?_
      rw [show 1-δ = 1 + -δ by ring, Real.rpow_add hXp, Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hδdecay (by positivity)
    refine mixed_cauchy_le d.F_lp d.W_lp (by positivity) ?_
    refine (mul_le_mul hφ (hWU _) (squareIntegral_nonneg _ _) (by positivity)).trans_eq ?_
    calc
      _ = (K * X)^2 * (L^C * L^(-C-2)) := by ring
      _ = _ := by rw [hlogprod]; dsimp [Z]; ring
  have hD : ∀ x ∈ d.p.coeff.support, ∀ y ∈ d.p.coeff.support, x ≠ y →
      ((x-y).natAbs.divisors.card : ℝ) ≤ D₀ * (X : ℝ)^(2*ε) := by
    intro x hx y hy hxy
    have hp := hdiv (x-y).natAbs (Int.natAbs_ne_zero.2 (sub_ne_zero.2 hxy))
    have hspan := support_difference_bound d.p d.span hx hy
    have hb : ((x-y).natAbs : ℝ) ≤ (X : ℝ)^2 := by
      exact hspan.trans (by nlinarith only [mul_le_mul_of_nonneg_left hLpoly hXp.le])
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hD₀.le)
    rw [Real.rpow_mul hXp.le, Real.rpow_two]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hb hε.le
  have hEnv : mixedIntegral V₁ d.F d.W ≤ 48 * K^2 * (1+D₀) * Z := by
    have hφ := envelope_piece_square_le_scaled hX d.chart d.p (K := K) hD₀.le hε₂ hε₁ d.σ_pos d.σ_inv d.mass
      hD (by simpa only [one_mul] using hεpow) d.F_lp d.F_measurable
    refine mixed_cauchy_le d.F_lp d.W_lp (by positivity) ?_
    refine (mul_le_mul hφ (hWU _) (squareIntegral_nonneg _ _) (by positivity)).trans ?_
    calc
      _ = 2304 * K^3 * (1 + D₀) * (X : ℝ)^2 * (L^C * L^(-C-2)) := by ring
      _ = 2304 * K^3 * (1 + D₀) * Z^2 := by rw [hlogprod]; dsimp [Z]; ring
      _ ≤ _ := by
        have hk := pow_le_pow_left₀ zero_le_one hK 1
        have hd : 1 ≤ 1 + D₀ := by linarith
        have h1 : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by decide)
        have h2 : 1 + D₀ ≤ (1 + D₀)^2 := by nlinarith only [sq_nonneg D₀, hD₀.le]
        have hh := mul_le_mul h1 h2 (by positivity : 0 ≤ 1 + D₀) (by positivity : 0 ≤ K^4)
        have hm := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2304 * Z^2)
        nlinarith only [hm]
  have hψ (m : ℕ) (hm : 0 < m) (hmX : (m : ℝ) ≤ X) :
      Integrable (fun α ↦ 4 * ‖d.Fd m α‖^2) haar ∧ (∀ α, 0 ≤ 4 * ‖d.Fd m α‖^2) ∧
      (∀ α ∈ U, ‖d.F α‖^2 ≤ 4 * ‖d.Fd m α‖^2) ∧
      ∀ w : ℝ, (m : ℝ) / X ≤ w → w ≤ 1 / 2 →
        ∫ α in stepWindow m w, 4 * ‖d.Fd m α‖^2 ∂haar ≤
        (4 * K * X * L^C) * (w + (X : ℝ)^(-θ)) := by
    have hmX' : m ≤ X := by exact_mod_cast hmX
    refine ⟨(d.Fd_lp m hm hmX').integrable_norm_pow (by decide) |>.const_mul 4,
      fun _ ↦ by positivity, fun α hα ↦ ?_, ?_⟩
    · have hh := usefulSpectrum_dominates d.p d.σ ρ K e c d.F (d.Fd m) (d.envelope m hm hmX') hα
      nlinarith only [pow_le_pow_left₀ (norm_nonneg (d.F α)) hh 2]
    · intro w hw hw'
      rw [integral_const_mul]
      have hh := mul_le_mul_of_nonneg_left (d.windows m hm hmX' w hw hw') (show (0:ℝ) ≤ 4 by norm_num)
      change 4 * squareIntegral (stepWindow m w) (d.Fd m) ≤ _
      change 4 * squareIntegral (stepWindow m w) (d.Fd m) ≤ 4 * (K * X * L^C * (w + (X : ℝ)^(-θ))) at hh
      nlinarith only [hh]
  let Hbudget : ℝ := 400 * K * X * L^(-2*C-2)
  have hhigh (i : ι) (hi : i ∈ d.indices) :
      squareIntegral (highRows d.p (d.rectangles i).M (d.rectangles i).N (d.rectangles i).short v U) d.F ≤
        Hbudget := by
    let r := d.rectangles i
    have hsize : ((r.M : ℝ) * r.N) ≤ K * X := d.rectangle_size i hi
    have hN : (r.N : ℝ) ≤ (X : ℝ)^2 := by
      have hMp : (1 : ℝ) ≤ r.M := by exact_mod_cast r.M_pos
      nlinarith only [hsize, mul_le_mul_of_nonneg_right hMp (Nat.cast_nonneg (α := ℝ) r.N),
        mul_le_mul_of_nonneg_right hKX hXp.le]
    have hY : 0 < d.Y := (show (0 : ℝ) < r.N by exact_mod_cast r.N_pos).trans_le (d.short_scales i hi).2
    have hdiag : (r.N : ℝ) * d.p.squareMass ≤ v / 4 := calc
      _ ≤ (r.N : ℝ) * (d.rowScale * (4 * d.Y * L^A)⁻¹) :=
        mul_le_mul_of_nonneg_left d.diagonal_mass (Nat.cast_nonneg _)
      _ ≤ d.Y * (d.rowScale * (4 * d.Y * L^A)⁻¹) := mul_le_mul_of_nonneg_right (d.short_scales i hi).2 (by positivity)
      _ = _ := by dsimp only [v]; rw [Real.rpow_neg hLp.le]; field_simp
    have hshort : d.rowScale⁻¹ / (r.N:ℝ) ≤ L^(-shortSideExponent C) := by
      rw [Real.rpow_neg hLp.le, div_le_iff₀ (by exact_mod_cast r.N_pos : (0:ℝ) < r.N)]
      rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLp _)]
      exact (d.short_scales i hi).1
    exact highRows_scaled_budget (by omega) hC hK₀ (by positivity) d.rowScale_pos d.rowScale_le_one
      hθdecay d.span hLpoly r hN hshort hdiag hU (d.F_lp.integrable_norm_pow (by decide))
      (fun _ ↦ sq_nonneg _) (fun m α ↦ 4 * ‖d.Fd m α‖^2) hψ
  have hhprod : (∑ _i ∈ d.indices, Hbudget) * squareIntegral U d.W ≤ (20*K^2*Z)^2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hup : (d.indices.card : ℝ) * Hbudget ≤ 400*K^2*X*L^(-C-2) := calc
      _ ≤ (K*L^C) * Hbudget := mul_le_mul_of_nonneg_right d.count (by dsimp [Hbudget]; positivity)
      _ = _ := by
        dsimp only [Hbudget]
        calc
          _ = 400*K^2*X*(L^C*L^(-2*C-2)) := by ring
          _ = _ := by rw [← Real.rpow_add hLp, show C + (-2*C-2) = -C-2 by ring]
    calc
      _ ≤ (400*K^2*X*L^(-C-2)) * (K*X*L^C) :=
        mul_le_mul hup (hWU _) (squareIntegral_nonneg _ _) (by positivity)
      _ = 400*K^3*Z^2 := by
        calc
          _ = 400*K^3*(X : ℝ)^2*(L^C*L^(-C-2)) := by ring
          _ = _ := by rw [hlogprod]; dsimp [Z]; ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (show 3 ≤ 4 by decide))
          (show 0 ≤ 400*Z^2 by positivity)
        nlinarith only [hh]
  have heprod : squareIntegral U d.F * squareIntegral U d.E ≤ (K*Z)^2 := calc
    _ ≤ (K*X*L^C) * (K*X*L^(-C-4)) := mul_le_mul (hFU _) hEUp (squareIntegral_nonneg _ _) (by positivity)
    _ ≤ (K*X*L^C) * (K*X*L^(-C-2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (show -C-4 ≤ -C-2 by linarith)) (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = (K*X)^2*(L^C*L^(-C-2)) := by ring
        _ = _ := by rw [hlogprod]; dsimp [Z]; ring
  let Bmode := 2 * K * X * L^(-3*C-1)
  have hlprod (i : ι) (hi : i ∈ d.indices) (m : ℕ) (hm : m ∈ (d.rectangles i).modes) :
      squareIntegral U d.F * (2 * (d.σ^2)⁻¹ *
        (∑ u ∈ Finset.range (d.rectangles i).M, ‖(d.rectangles i).longWeight m ((d.rectangles i).M+u)‖^2) *
        (L^C)^2 * (v * (d.rectangles i).N)) ≤ Bmode^2 := by
    let r := d.rectangles i
    calc
      _ = squareIntegral U d.F * (2 * ((d.σ^2)⁻¹*d.rowScale) *
          (∑ u ∈ Finset.range r.M, ‖r.longWeight m (r.M+u)‖^2) * (L^C)^2 * (L^(-A)*r.N)) := by
        dsimp only [v,r]; ring
      _ ≤ (K*X*L^C)*(2 * L^(2*C) * ((r.M : ℝ)*(L^C)^2) * (L^C)^2 * (L^(-A)*r.N)) := by
        gcongr <;> first | exact hFU U | exact hσpow | exact d.long_mass i hi m hm
      _ = (2*K*X) * ((r.M : ℝ)*r.N) * (L^(7*C) * L^(-A)) := by
        have hh : L^(2*C) = (L^C)^2 := by rw [two_mul, Real.rpow_add hLp, pow_two]
        rw [show 7*C = C + (2*C) + (2*C) + (2*C) by ring]
        simp only [Real.rpow_add hLp, hh]
        ring
      _ ≤ (2*K^2*(X : ℝ)^2) * (L^(7*C) * L^(-A)) := by
        have hh := mul_le_mul_of_nonneg_left (d.rectangle_size i hi) (show 0 ≤ 2*K*X by positivity)
        have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ L^(7*C)*L^(-A) by positivity)
        simpa only [r, show (2*K*X)*(K*X) = 2*K^2*(X : ℝ)^2 by ring] using hh'
      _ ≤ (2*K^2*(X : ℝ)^2) * L^(-6*C-2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_add hLp]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        dsimp [A, rowThresholdExponent]
        linarith
      _ ≤ _ := by
        dsimp only [Bmode]
        rw [mul_pow, ← Real.rpow_mul_natCast hLp.le]
        rw [show (-3*C-1) * ((2 : ℕ) : ℝ) = -6*C-2 by push_cast; ring]
        nlinarith only [show 0 ≤ K^2*(X : ℝ)^2*L^(-6*C-2) by positivity]
  have hUmain := integrate_rectangle_mixture d.indices d.rectangles hU d.p hσ
    (fun _ hα ↦ hα.1.1) hv.le d.F d.W d.E d.F_lp d.W_lp hE (fun α _ ↦ d.decompose α)
    (fun _ ↦ Hbudget) (L^C) (by positivity) hhigh d.short_bound
    (Bhigh := 20*K^2*Z) (Berr := K*Z) (Bmode := Bmode) (by positivity) (by positivity)
    (by dsimp [Bmode]; positivity) hhprod heprod hlprod
  have hsum : (∑ i ∈ d.indices, (∑ m ∈ (d.rectangles i).modes, ‖(d.rectangles i).coefficient m‖) * Bmode) ≤
      2 * K^2 * Z := calc
    _ ≤ ∑ _i ∈ d.indices, L^C * Bmode := Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (d.mode_mass i hi) (by dsimp [Bmode]; positivity)
    _ ≤ (K*L^C) * (L^C*Bmode) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right d.count (by dsimp [Bmode]; positivity)
    _ ≤ _ := by
      dsimp only [Bmode, Z]
      have hpow : L^C * L^C * L^(-3*C-1) ≤ L⁻¹ := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*K^2*X by positivity)
      nlinarith only [hh]
  let sets : Fin 3 → Set Torus := ![V₀, V₁, U]
  have hsets (i : Fin 3) : MeasurableSet (sets i) := by fin_cases i <;> assumption
  have hcover (α : Torus) (hα : α ∈ S d.p d.σ) : ∃ i ∈ (Finset.univ : Finset (Fin 3)), α ∈ sets i := by
    by_cases h₀ : α ∈ V₀
    · exact ⟨0, Finset.mem_univ _, h₀⟩
    · have h₁ : α ∈ S₁ := ⟨hα, (show (X : ℝ)^ρ ≤ c.height α from le_of_not_gt h₀)⟩
      by_cases h₂ : α ∈ U
      · exact ⟨2, Finset.mem_univ _, h₂⟩
      · exact ⟨1, Finset.mem_univ _, h₁, h₂⟩
  have hAll := integral_finset_cover_le (measurableSet_probability_spectrum d.p d.σ)
    (mixed_integrable d.F_lp d.W_lp) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    Finset.univ sets (fun i _ ↦ hsets i) hcover
  rw [Fin.sum_univ_three] at hAll
  change mixedIntegral (S d.p d.σ) d.F d.W ≤ _ at hAll
  have hAll' := hAll.trans (add_le_add (add_le_add hlow hEnv) (hUmain.trans (add_le_add_right hsum _)))
  refine hAll'.trans ?_
  have hk : K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_left hK hK₀]
  have hkd : K^2 ≤ K^2*(1+D₀) := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have hke := mul_le_mul_of_nonneg_right (hk.trans hkd) hZ
  have hkk := mul_le_mul_of_nonneg_right hkd hZ
  calc
    _ ≤ 100 * K^2 * (1+D₀) * Z := by
      nlinarith only [hke, hkk, show 0 ≤ K^2*(1+D₀)*Z by positivity]
    _ = _ := by dsimp [Z]; ring

theorem l15_primeSchurClosure (ι : Type*) {C K ρ ν θ δ e : ℝ}
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hθ : 0 < θ) (hδ : 0 < δ) (_he : 0 ≤ e)
    (heρ : 2 * e < ρ) (heν : 2 * e < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ d : PrimeSchurData ι X C K ρ ν θ δ e,
      mixedIntegral (S d.p d.σ) d.F d.W ≤ B * (X : ℝ) / logScale X := by
  obtain ⟨B,hB,h⟩ := l15_scaledPrimeSchurClosure ι hC hK hθ hδ
    (by simpa only [add_zero] using heρ) (by simpa only [add_zero] using heν)
  refine ⟨B,hB,?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with X h hX
  intro d
  have hL := zero_lt_one.trans_le (logScale_one_le hX)
  let d' : ScaledPrimeSchurData ι X C K ρ ν θ δ e 0 :=
    { d.toPrimeSchurCore with
      σ_pos := (Real.rpow_pos_of_pos hL _).trans_le d.σ_min
      σ_inv := by simpa only [Real.rpow_zero, mul_one] using inverse_square_threshold hL d.σ_min
      rowScale := 1
      rowScale_pos := zero_lt_one
      rowScale_le_one := le_rfl
      rowScale_inv := by simp
      low_factor := by simpa only [mul_one] using inverse_square_threshold hL d.σ_min
      short_scales := by simpa only [inv_one, one_mul] using d.short_scales
      diagonal_mass := by simpa only [one_mul] using d.diagonal_mass }
  exact h d'

#print axioms l15_scaledPrimeSchurClosure
#print axioms l15_primeSchurClosure

end
end L15
end GoldbachT12
