import GoldbachB1.DS6FrozenBoxes
import GoldbachB1.DS6PrefixSpectrum
import Goldbach.DoubleSieve6PiecesPairPrefix

/-! Geometry and absolute coefficients of the actual paired free boxes. -/

open Filter Finset Goldbach Goldbach.DS5Plan Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open private sides_card_log from Goldbach.SieveRangePiecesAuxLevel

noncomputable section

theorem circleBoxSum_coe_real (X : ℕ) (b : TwoSmoothBox) (y : ℝ) :
    circleBoxSum X b (y : Torus) = boxSum X b y := by
  rw [← AddCircle.coe_fract y, circleBoxSum_coe X b ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  simpa only [boxSum, Int.fract_add_floor] using
    (Goldbach.DoubleSieve5TypeI2Shell.boxSumWith_add_int X b (fun _ _ _ ↦ True) (Int.fract y) ⌊y⌋).symm

theorem frozenPairedCoefficient_norm (D : DS6.Table) (hD : D.Valid) {X : ℕ} (hX : 3 ≤ X)
    (k : ℕ × ℕ × ℕ) (a b : ℕ) (z H : ℝ) :
    ‖frozenPairedCoefficient D k X a b z H‖ ≤ 2 * coefficientBudget D * logScale X := by
  have hlog : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  have hscale : |Real.log (x X) / (D.scale : ℝ)| ≤ logScale X := by
    rw [abs_of_nonneg (div_nonneg hlog (Nat.cast_nonneg _))]
    exact (div_le_self hlog (Nat.one_le_cast.mpr hD)).trans (SieveRangePieces.log_x_le_L hX)
  rw [frozenPairedCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_mul]
  calc
    _ ≤ (logScale X * (2 * coefficientBudget D)) * (1 * 1) := by
      have h₀ := zero_le_one.trans (logScale_one_le (show 1 ≤ X by omega))
      have h₁ := mul_le_mul hscale (rectangleCoeff_abs_le D k) (abs_nonneg _) h₀
      exact mul_le_mul h₁
        (mul_le_mul (singlePrefixFactor_norm_le_one z H a) (singlePrefixFactor_norm_le_one z H b) (norm_nonneg _) zero_le_one)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg h₀ (mul_nonneg (by norm_num) (coefficientBudget_pos D).le))
    _ = _ := by ring

private theorem prefixLogScale_le {X m : ℕ} (hX : 0 < X) : logScale (prefixScale X m) ≤ logScale X := by
  have hpY : 0 < prefixScale X m := Nat.succ_pos _
  have hp : prefixScale X m ≤ X := by
    unfold prefixScale
    have := Nat.div_le_self (X - 1) m
    omega
  have hpos : (0 : ℝ) < 2 * (prefixScale X m : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr hpY)
  have hscaled : (2 : ℝ) * (prefixScale X m : ℝ) ≤ 2 * (X : ℝ) := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by norm_num)
  unfold logScale
  exact add_le_add_right (Real.log_le_log hpos hscaled) 1

theorem frozenPrefixBoxIndices_card (g : Grid) {X : ℕ} (hX : 3 ≤ X) {z H : ℝ} (hH : 0 ≤ H)
    (hscale : ∀ p ∈ prefixIndices z H X ×ˢ prefixIndices z H X, 3 ≤ prefixScale X (p.1 * p.2)) :
    (frozenPrefixBoxIndices g X z H).card ≤ H ^ 2 * (rectangleKeys g).card * (2 * logScale X) ^ 3 := by
  let U := prefixIndices z H X
  let C : ℝ := (rectangleKeys g).card * (2 * logScale X) ^ 3
  have hlog : 0 ≤ logScale X := zero_le_one.trans (logScale_one_le (by omega : 1 ≤ X))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcard (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) :
      let S := srSides (prefixScale X (p.1 * p.2))
      ((rectangleKeys g ×ˢ (S ×ˢ S ×ˢ S)).card : ℝ) ≤ C := by
    intro S
    have hS : (S.card : ℝ) ≤ 2 * logScale X :=
      (sides_card_log (hscale p hp)).trans (mul_le_mul_of_nonneg_left (prefixLogScale_le (m := p.1 * p.2) (by omega)) (by norm_num))
    simp only [card_product, Nat.cast_mul, C, pow_succ, pow_zero, one_mul]
    rw [show 2 * logScale X * (2 * logScale X) * (2 * logScale X) =
      2 * logScale X * (2 * logScale X * (2 * logScale X)) by ring]
    gcongr
  calc
    _ = ∑ p ∈ U ×ˢ U, (↑(let S := srSides (prefixScale X (p.1 * p.2));
        (rectangleKeys g ×ˢ (S ×ˢ S ×ˢ S)).card) : ℝ) := by
      simp only [frozenPrefixBoxIndices, card_sigma, Nat.cast_sum, U]
    _ ≤ ∑ _p ∈ U ×ˢ U, C := sum_le_sum hcard
    _ ≤ H ^ 2 * C := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← pow_two]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (prefixIndices_card z H X hH) _) hC
    _ = _ := by dsimp only [C]; ring

theorem frozenPrefixBox_coefficient_sum (g : Grid) (D : DS6.Table) (hD : D.Valid) {X : ℕ} (hX : 3 ≤ X)
    {z H : ℝ} (hH : 0 ≤ H)
    (hscale : ∀ p ∈ prefixIndices z H X ×ˢ prefixIndices z H X, 3 ≤ prefixScale X (p.1 * p.2)) :
    (∑ i ∈ frozenPrefixBoxIndices g X z H, ‖frozenPairedCoefficient D i.2.1 X i.1.1 i.1.2 z H‖) ≤
      (16 * coefficientBudget D * (rectangleKeys g).card) * logScale X ^ 4 * H ^ 2 := by
  calc
    _ ≤ (frozenPrefixBoxIndices g X z H).card * (2 * coefficientBudget D * logScale X) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := frozenPrefixBoxIndices g X z H) (fun i _ ↦ frozenPairedCoefficient_norm D hD hX i.2.1 i.1.1 i.1.2 z H)
    _ ≤ (H ^ 2 * (rectangleKeys g).card * (2 * logScale X) ^ 3) * (2 * coefficientBudget D * logScale X) :=
      mul_le_mul_of_nonneg_right (frozenPrefixBoxIndices_card g hX hH hscale)
        (mul_nonneg (mul_nonneg (by norm_num) (coefficientBudget_pos D).le)
          (zero_le_one.trans (logScale_one_le (by omega : 1 ≤ X))))
    _ = _ := by ring

theorem eventually_frozenPrefixBox_geometry (g : Grid) (hg : 0 < g.denominator)
    {θ v : ℝ} (hθ : θ < 1) (hv : 0 ≤ v) (hshort : knotExponent g g.shortLimit < (1 - θ) * v) :
    ∀ᶠ X : ℕ in atTop, ∀ (z : ℝ) (Z : ℕ) (out : ℝ × ℝ), x X / 4 ≤ out.1 →
      ∀ i ∈ frozenPrefixBoxIndices g X z (x X ^ (θ / 2)),
        let m := i.1.1 * i.1.2
        let Y' := prefixScale X m
        let b := frozenPrefixBox g X Z out i
        (b ∈ primeBoxes Y' ∧ FixedBox Y' b 64 ∧ b.short ≤ x Y' ^ v) ∨
          (∀ α, circleBoxSum Y' b α = 0) := by
  filter_upwards [eventually_ge_atTop (5 : ℕ), eventually_prefixScale_atTop hθ 3,
    eventually_prefixScale_short (C := 1) hv hshort] with X hX hsize hpow
  intro z Z out hout i hi
  let a := i.1.1
  let b := i.1.2
  let m := a * b
  let Y' := prefixScale X m
  let B := frozenPrefixBox g X Z out i
  have hX₀ : 0 < X := by omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hX₅ : (5 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hlo : 1 < out.1 := by linarith only [hX₅, hout]
  obtain ⟨hp, hk⟩ := mem_sigma.mp hi
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  have ha₀ := (mem_Icc.mp (mem_filter.mp ha).1).1
  have hb₀ := (mem_Icc.mp (mem_filter.mp hb).1).1
  have hm : 0 < m := Nat.mul_pos ha₀ hb₀
  have hmθ : (m : ℝ) ≤ x X ^ θ := by
    have h := pairedPrefix_product_le (r := θ / 2) hX₀ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    simpa only [m, a, b, x, show 2 * (θ / 2) = θ by ring] using h
  have hmX : m ≤ X := Nat.cast_le.mp (hmθ.trans ((Real.rpow_le_rpow_of_exponent_le hx hθ.le).trans_eq (Real.rpow_one _)))
  obtain ⟨hD, hUV⟩ := mem_product.mp (mem_product.mp hk).2
  obtain ⟨hU, hV⟩ := mem_product.mp hUV
  by_cases hw : ∃ q ∈ dyad Y' i.2.2.1, ∃ u ∈ dyad Y' i.2.2.2.1, ∃ w ∈ dyad Y' i.2.2.2.2,
      frozenPairedTerm g i.2.1 X Z a b q u w out
  · obtain ⟨q, hq, u, hu, w, hw, h⟩ := hw
    have hD' : (1 : ℝ) ≤ i.2.2.1 := Nat.one_le_cast.mpr (SieveRangePieces.mem_sides_bounds hD).1
    have hU' : (1 : ℝ) ≤ i.2.2.2.1 := Nat.one_le_cast.mpr (SieveRangePieces.mem_sides_bounds hU).1
    have hV' : (1 : ℝ) ≤ i.2.2.2.2 := Nat.one_le_cast.mpr (SieveRangePieces.mem_sides_bounds hV).1
    have hbase : out.1 ≤ x X := h.2.2.2.2.2.1.1.le.trans (Nat.cast_le.mpr h.2.2.2.2.2.2)
    have hγ : 0 ≤ knotExponent g g.shortLimit := by unfold knotExponent; positivity
    have hq' := (below_iff g hg hlo h.1.pos).mp h.2.2.1.1
    have hmagnitude : (i.2.2.1 : ℝ) ≤ x X ^ knotExponent g g.shortLimit :=
      ((mem_filter.mp hq).2.1.trans hq'.le).trans
        (Real.rpow_le_rpow (zero_le_one.trans hlo.le) hbase hγ)
    left
    refine ⟨ds6PrefixBox_family (hsize m hm hmθ) _ _ _ _ hD' _ _ _ _,
      ds6PrefixBox_geometry ha₀ hb₀ hmX _ hD' hU' hV' _ _ _ _ hout hq hu hw
        h.2.2.2.2.2.1 h.2.2.2.2.2.2, ?_⟩
    exact hmagnitude.trans (by simpa only [Y', m, a, b, x, one_mul] using hpow m hm hmθ)
  · right
    intro α
    let y : ℝ := AddCircle.equivIco (1 : ℝ) 0 α
    rw [← show (y : Torus) = α from AddCircle.coe_equivIco, circleBoxSum_coe_real]
    have hz := frozenPrefixBox_atoms (Z := Z) hX₀ g out hlo i ha₀ hb₀ (y / (m : ℝ))
    change boxSum Y' B ((m : ℝ) * (y / (m : ℝ))) = _ at hz
    have he : (m : ℝ) * (y / (m : ℝ)) = y := by field_simp [Nat.cast_ne_zero.mpr hm.ne']
    rw [he] at hz
    change boxSum Y' B y = 0
    rw [hz]
    exact sum_eq_zero fun q hq ↦ sum_eq_zero fun u hu ↦ sum_eq_zero fun w hw' ↦
      if_neg fun h ↦ hw ⟨q, hq, u, hu, w, hw', h⟩

#print axioms circleBoxSum_coe_real
#print axioms frozenPrefixBox_coefficient_sum
#print axioms eventually_frozenPrefixBox_geometry

end

end GoldbachT12.B1
