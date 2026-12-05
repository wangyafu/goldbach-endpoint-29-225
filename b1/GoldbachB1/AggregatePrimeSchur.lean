import GoldbachT12.Endpoint.BranchClosure
import Batteries.Tactic.OpenPrivate

/-! The L15 Schur estimate for a sharp weight represented as a finite sum of
L16 branches. The free term is estimated after summing the branches. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace GoldbachT12.B1

open L15 L16 L22 Endpoint
open private rectangleCount_scaled from GoldbachT12.Endpoint.BranchClosure

noncomputable section

structure CenteredSlice (X : ℕ) (C K ρ t δ e : ℝ) where
  chart : WideFareyChart X
  F : Torus → ℂ
  Fd : ℕ → Torus → ℂ
  W : Torus → ℂ
  F_measurable : Measurable F
  F_lp : MemLp F 2 haar
  Fd_lp : ∀ d : ℕ, 0 < d → d ≤ X → MemLp (Fd d) 2 haar
  W_lp : MemLp W 2 haar
  total_square : squareIntegral Set.univ F + squareIntegral Set.univ W ≤ K * X * logScale X ^ C
  low_square : squareIntegral {α | chart.toFareyChart.height α < (X : ℝ) ^ ρ} F ≤ K * (X : ℝ) ^ (1 - δ)
  envelope : ∀ d : ℕ, 0 < d → d ≤ X → ∀ α, (X : ℝ) ^ ρ ≤ chart.toFareyChart.height α →
    ‖F α - Fd d α‖ ≤ amplitudeEnvelope chart.toFareyChart K e α
  windows : ∀ d : ℕ, 0 < d → d ≤ X → ∀ w : ℝ, (d : ℝ) / X ≤ w → w ≤ 1 / 2 →
    squareIntegral (stepWindow d w) (Fd d) ≤ K * X * logScale X ^ C * (w + (X : ℝ) ^ (-t))

def aggregateBranchRemainder {ι : Type*} {d b : ι → ℕ} (J : Finset ι)
    (branches : (j : ι) → RoughPrimeBranch (d j) (b j)) (X Z : ℕ) (z H : ℝ) (α : Torus) : ℂ :=
  (∑ j ∈ J, finiteTransform X (productFreePart (branches j) z H Z) α) +
    ∑ j ∈ J, finiteTransform X (productError (branches j) z H Z) α

def aggregateBranchRectangles {ι : Type*} (J : Finset ι) (b : ι → ℕ) (X Z : ℕ) (z : ℝ) :
    Finset (Σ _ : ι, RectangleIndex) := J.sigma fun j ↦ rectangleIndices (b j) X z Z

theorem aggregateBranch_decomposition {ι : Type*} {d b : ι → ℕ} (J : Finset ι)
    (branches : (j : ι) → RoughPrimeBranch (d j) (b j)) (X Z : ℕ) {z H : ℝ} (hz : z ≤ Z) (α : Torus) :
    (∑ j ∈ J, finiteTransform X ((branches j).originalWeight Z) α) =
      aggregateBranchRemainder J branches X Z z H α + ∑ i ∈ aggregateBranchRectangles J b X Z z,
        ((branches i.1).signedRectangle X z Z i.2).value α := by
  calc
    _ = ∑ j ∈ J, (finiteTransform X (productFreePart (branches j) z H Z) α +
        (∑ i ∈ rectangleIndices (b j) X z Z, ((branches j).signedRectangle X z Z i).value α) +
        finiteTransform X (productError (branches j) z H Z) α) :=
      sum_congr rfl fun j _ ↦ product_decomposition (branches j) X Z hz α
    _ = _ := by
      rw [aggregateBranchRemainder, aggregateBranchRectangles, sum_sigma]
      simp only [sum_add_distrib]
      abel

private theorem aggregateBranchRectangles_card {ι : Type*} (J : Finset ι) (b : ι → ℕ)
    {X : ℕ} (hX : 1 ≤ X) (Z : ℕ) (z : ℝ) {C K : ℝ} (hC : 2 ≤ C)
    (hJ : ∑ j ∈ J, 9 * (b j : ℝ) ≤ K) :
    (aggregateBranchRectangles J b X Z z).card ≤ K * logScale X ^ C := by
  rw [aggregateBranchRectangles, card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ J, (9 * (b j : ℝ)) * logScale X ^ C := sum_le_sum fun j _ ↦ rectangleCount_scaled hX hC le_rfl
    _ = (∑ j ∈ J, 9 * (b j : ℝ)) * logScale X ^ C := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity [logScale_one_le hX])

set_option maxHeartbeats 1000000 in
private def CenteredSlice.toPrimeSchurCore {ι : Type*} {d b : ι → ℕ} (J : Finset ι)
    (branches : (j : ι) → RoughPrimeBranch (d j) (b j)) {X Z : ℕ} {C K ρ t δ e A r : ℝ}
    (v : CenteredSlice X C K ρ t δ e) (hX : 1 ≤ X) (hC : 2 ≤ C) (hK : 1 ≤ K)
    (hJ : ∑ j ∈ J, 9 * (b j : ℝ) ≤ K)
    (hCL : ∀ j ∈ J, (2 ^ (2 * d j) - 1 : ℕ) + 3 ≤ 2 * C)
    (hL8 : 8 ≤ logScale X) (hLA : 2 * A ^ 2 ≤ logScale X)
    (hscale : ∀ j ∈ J, ‖(branches j).scale‖ ≤ A * logScale X)
    (hW : ∀ α, v.W α = ∑ j ∈ J, finiteTransform X ((branches j).originalWeight Z) α)
    (p : ProbabilityWeight) {σ z : ℝ} (hσ₁ : σ ≤ 1)
    (hspan : p.HasSpanAtMost ((X : ℝ) * logScale X ^ C)) (hmass : p.squareMass ≤ (X : ℝ) ^ (-t))
    (hz : z ≤ Z)
    (hE : squareIntegral (S' p σ ρ v.chart.toFareyChart) (aggregateBranchRemainder J branches X Z z (↑X ^ r)) ≤
      K * X * logScale X ^ (-C - 4)) : PrimeSchurCore (Σ _ : ι, RectangleIndex) X C K ρ t t δ e where
  chart := v.chart
  p := p
  σ := σ
  σ_max := hσ₁
  span := hspan
  mass := hmass
  F := v.F
  Fd := v.Fd
  W := v.W
  E := aggregateBranchRemainder J branches X Z z (↑X ^ r)
  F_measurable := v.F_measurable
  F_lp := v.F_lp
  W_lp := v.W_lp
  Fd_lp := v.Fd_lp
  total_square := v.total_square
  low_square := v.low_square
  envelope := v.envelope
  windows := v.windows
  thin_square := by
    -- State the integral explicitly to keep the elaborator from unfolding it.
    change squareIntegral (S' p σ ρ v.chart.toFareyChart) (aggregateBranchRemainder J branches X Z z (↑X ^ r)) ≤
      K * X * logScale X ^ (-C - 4)
    exact hE
  indices := aggregateBranchRectangles J b X Z z
  rectangles i := (branches i.1).signedRectangle X z Z i.2
  decompose α := (hW α).trans (aggregateBranch_decomposition J branches X Z hz α)
  count := aggregateBranchRectangles_card J b hX Z z hC hJ
  rectangle_size := by
    intro i hi
    obtain ⟨hj, hk⟩ := mem_sigma.mp hi
    have hu := (l16_rectangle_budgets (branches i.1) hX (hscale i.1 hj) hk).1
    exact (by exact_mod_cast hu : (((branches i.1).signedRectangle X z Z i.2).M : ℝ) *
      ((branches i.1).signedRectangle X z Z i.2).N ≤ X).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg X))
  mode_mass := by
    intro i hi
    obtain ⟨hj, hk⟩ := mem_sigma.mp hi
    refine (l16_rectangle_budgets (branches i.1) hX (hscale i.1 hj) hk).2.2.2.2.1.trans ?_
    have hL := logScale_one_le hX
    calc
      _ ≤ logScale X ^ 2 := (mul_le_mul_of_nonneg_right hL8 (zero_le_one.trans hL)).trans_eq (by ring)
      _ ≤ _ := by rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_le hL hC
  long_mass := by
    intro i hi m _
    obtain ⟨hj, hk⟩ := mem_sigma.mp hi
    let M := (((branches i.1).signedRectangle X z Z i.2).M : ℝ)
    let L := logScale X
    let G : ℕ := 2 ^ (2 * d i.1) - 1
    have hL := logScale_one_le hX
    have hLp := zero_lt_one.trans_le hL
    have hb := (l16_rectangle_budgets (branches i.1) hX (hscale i.1 hj) hk).2.2.2.2.2.2 m
    refine hb.trans ?_
    change (A * L) ^ 2 * (2 * M) * L ^ G ≤ M * (L ^ C) ^ 2
    calc
      _ = M * (2 * A ^ 2) * (L ^ 2 * L ^ G) := by ring
      _ ≤ M * L * (L ^ 2 * L ^ G) := by gcongr
      _ = M * L ^ ((G : ℝ) + 3) := by
        have hp : L * (L ^ 2 * L ^ G) = L ^ ((G : ℝ) + 3) := by
          calc
            _ = L ^ (1 : ℝ) * (L ^ (2 : ℝ) * L ^ (G : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_natCast L G]
              exact congrArg (fun x : ℝ ↦ L * (x * L ^ G)) (Real.rpow_natCast L 2).symm
            _ = _ := by rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]; congr 1; ring
        rw [mul_assoc M, hp]
      _ ≤ _ := by
        rw [← Real.rpow_natCast (L ^ C) 2, ← Real.rpow_mul hLp.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hL
          (by simpa only [G, Nat.cast_ofNat, mul_comm C] using hCL i.1 hj)
  short_bound := by
    intro i hi m _ n _
    obtain ⟨hj, hk⟩ := mem_sigma.mp hi
    exact ((l16_rectangle_budgets (branches i.1) hX (hscale i.1 hj) hk).2.2.2.2.2.1 m n).trans
      (Real.one_le_rpow (logScale_one_le hX) (by linarith))
  Y := Z

def CenteredSlice.toScaledPrimeSchur {ι : Type*} {d b : ι → ℕ} (J : Finset ι)
    (branches : (j : ι) → RoughPrimeBranch (d j) (b j)) {X Z : ℕ} {C K ρ t δ e A s r : ℝ}
    (v : CenteredSlice X C K ρ t δ e) (hX : 1 ≤ X) (hC : 2 ≤ C) (hK : 1 ≤ K)
    (hJ : ∑ j ∈ J, 9 * (b j : ℝ) ≤ K)
    (hCL : ∀ j ∈ J, (2 ^ (2 * d j) - 1 : ℕ) + 3 ≤ 2 * C)
    (hL8 : 8 ≤ logScale X) (hLA : 2 * A ^ 2 ≤ logScale X)
    (hscale : ∀ j ∈ J, ‖(branches j).scale‖ ≤ A * logScale X)
    (hW : ∀ α, v.W α = ∑ j ∈ J, finiteTransform X ((branches j).originalWeight Z) α)
    (p : ProbabilityWeight) {σ z : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hσi : (σ ^ 2)⁻¹ ≤ (X : ℝ) ^ s)
    (hspan : p.HasSpanAtMost ((X : ℝ) * logScale X ^ C)) (hmass : p.squareMass ≤ (X : ℝ) ^ (-t))
    (hdiag : p.squareMass ≤ σ ^ 2 * (4 * (Z : ℝ) * logScale X ^ rowThresholdExponent C)⁻¹)
    (hz : z ≤ Z) (hshort : (σ ^ 2)⁻¹ * logScale X ^ shortSideExponent C ≤ z / 2)
    (hE : squareIntegral (S' p σ ρ v.chart.toFareyChart) (aggregateBranchRemainder J branches X Z z (↑X ^ r)) ≤
      K * X * logScale X ^ (-C - 4)) : ScaledPrimeSchurData (Σ _ : ι, RectangleIndex) X C K ρ t t δ e s := by
  let core := v.toPrimeSchurCore J branches hX hC hK hJ hCL hL8 hLA hscale hW p hσ₁ hspan hmass hz hE
  exact { core with
    σ_pos := hσ
    σ_inv := hσi.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (logScale_one_le hX) (by positivity)))
    rowScale := σ ^ 2
    rowScale_pos := sq_pos_of_pos hσ
    rowScale_le_one := pow_le_one₀ hσ.le hσ₁
    rowScale_inv := hσi
    low_factor := by
      change (σ ^ 2)⁻¹ * σ ^ 2 ≤ _
      rw [inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')]
      exact Real.one_le_rpow (logScale_one_le hX) (by positivity)
    short_scales := by
      intro i hi
      obtain ⟨hj, hk⟩ := mem_sigma.mp hi
      have u := l16_rectangle_budgets (branches i.1) hX (hscale i.1 hj) hk
      exact ⟨hshort.trans u.2.1.le, u.2.2.1.le⟩
    diagonal_mass := hdiag }

#print axioms aggregateBranch_decomposition
#print axioms CenteredSlice.toScaledPrimeSchur

end

end GoldbachT12.B1
