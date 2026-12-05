import GoldbachB1.SingleFreeTypeI
import GoldbachB1.SingleFreeBudget
import GoldbachB1.TypeIEndpoint

/-! The continuous spectrum bound for an ordinary DS6 column after prefix truncation. -/

open Filter Finset Goldbach
open scoped Classical

namespace GoldbachT12.B1

open L16 L22

noncomputable section

theorem eventually_singleFree_pointwise {τ : Type*} {k : ℕ} (W : τ → ℕ → Finset (BranchLogForm (k + 1)))
    (scale : ℕ → ℂ) {u A : ℝ} (hu : u ≤ 1) (hA : 0 ≤ A)
    (hscale : ∀ᶠ X : ℕ in atTop, ‖scale X‖ ≤ A * logScale X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (i : τ) (z H : ℝ) (Z : ℕ),
      (∀ m ∈ Icc 1 (Y X), ∀ j ∈ Ioc 0 (X / m), ∀ d ∈ m.divisors,
        singleFreeWeight (k := k) z H Z (scale X) m d ≠ 0 →
        (∀ g ∈ W i X, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) → (m : ℝ) ≤ x X ^ u) →
      ∀ (chart : NarrowFareyChart X) (α : Torus), 8 ≤ chart.height α →
        ‖finiteTransform X (productFreePart (singlePrimeBranch (W i X) (scale X)) z H Z) α‖ ≤
          x X ^ ε * (x X ^ u + x X / chart.height α) := by
  let coeff (q : τ × ℝ × ℝ × ℕ) (X m d : ℕ) :=
    singleFreeWeight (k := k) q.2.1 q.2.2.1 q.2.2.2 (scale X) m d
  have hbudget := ordinary_typeI_continuous hu (singleFreePieces u)
    (fun q X m d ↦ (singleFreeEndpoints (W q.1 X) X m d).1)
    (fun q X m d ↦ (singleFreeEndpoints (W q.1 X) X m d).2) coeff (by
      intro δ hδ
      filter_upwards [eventually_singleFreeWeight_budget (k := k) scale hA hscale δ hδ] with X hX
      intro q m hm
      by_cases hm' : (m : ℝ) ≤ x X ^ u
      · simpa only [singleFreePieces, if_pos hm', not_lt_of_ge hm', false_implies, and_true, coeff] using
          hX m hm q.2.1 q.2.2.1 q.2.2.2
      · have hz : singleFreePieces u X m = ∅ := if_neg hm'
        refine ⟨?_, fun _ ↦ hz⟩
        rw [hz, sum_empty]
        exact Real.rpow_nonneg (show 0 ≤ x X from Nat.cast_nonneg X) δ) ε hε
  filter_upwards [hbudget] with X hX
  intro i z H Z hsupp chart α hα
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 α
  have ha : (a : Torus) = α := AddCircle.coe_equivIco
  rw [← ha, singleFree_typeIWindowSum (W i X) (scale X) u z H a hsupp]
  exact hX (i, z, H, Z) chart a (by rwa [ha])

/-- The outer threshold is uniform in the sieve cutoffs and in the probability weight.
The support condition is verified separately from the actual DS6 Type I wall. -/
theorem eventually_singleFree_square {τ : Type*} {k : ℕ} (W : τ → ℕ → Finset (BranchLogForm (k + 1)))
    (scale : ℕ → ℂ) {u t ρ s A B : ℝ} (hu : u ≤ 1) (hut : 2 * u < 1 + t)
    (ht : 0 < t) (hρ : 0 < ρ) (hsρ : s < ρ) (hA : 0 ≤ A)
    (hscale : ∀ᶠ X : ℕ in atTop, ‖scale X‖ ≤ A * logScale X) :
    ∀ᶠ X : ℕ in atTop, ∀ (i : τ) (z H : ℝ) (Z : ℕ),
      (∀ m ∈ Icc 1 (Y X), ∀ j ∈ Ioc 0 (X / m), ∀ d ∈ m.divisors,
        singleFreeWeight (k := k) z H Z (scale X) m d ≠ 0 →
        (∀ g ∈ W i X, g.Holds (j * m) (singlePrimeLabels k (j * m) d)) → (m : ℝ) ≤ x X ^ u) →
      ∀ (chart : NarrowFareyChart X) (p : ProbabilityWeight) {σ : ℝ},
        0 < σ → p.HasSpanAtMost ((X : ℝ) ^ 2) →
        (σ ^ 2)⁻¹ ≤ (X : ℝ) ^ s → (σ ^ 2)⁻¹ * p.squareMass ≤ (X : ℝ) ^ (-t) →
        L15.squareIntegral (S' p σ ρ chart.toFareyChart)
          (finiteTransform X (productFreePart (singlePrimeBranch (W i X) (scale X)) z H Z)) ≤
            (X : ℝ) * logScale X ^ (-B) := by
  obtain ⟨e, C, he, hC, hI⟩ := typeI_strictEndpoint_square hut ht hsρ
  obtain ⟨M, hM⟩ := exists_nat_ge (B + 2)
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of (36 * C) e M he
  have hh := ((tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 : ℝ)
  filter_upwards [eventually_singleFree_pointwise W scale hu hA hscale e he,
    eventually_ge_atTop (3 : ℕ), eventually_ge_atTop Xl, hh] with X hpoint hX hXl hheight
  intro i z H Z hsupport chart p σ hσ hspan hσpow hmass
  have hX₁ : 1 ≤ X := by omega
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL := logScale_one_le hX₁
  have hL₀ := zero_lt_one.trans_le hL
  have hbound := hI hX₁ (narrowToWide (by omega) chart) p hσ (K := 1) zero_le_one hspan hσpow hmass
    (Endpoint.finiteTransform_memLp _ _) (by
      intro α hα
      simpa only [one_mul, narrowToWide, x] using hpoint i z H Z hsupport chart α (hheight.trans hα.2))
  have hdyad : (Nat.log 2 (3 * X) : ℝ) + 1 ≤ 6 * logScale X := by
    have hx3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    have h3X : ((3 * X : ℕ) : ℝ) ≤ (X : ℝ)^2 := by push_cast; nlinarith
    exact (add_le_add_left (show (Nat.log 2 (3 * X) : ℝ) ≤ (Nat.clog 2 (3 * X) : ℝ) by
      exact_mod_cast Nat.log_le_clog 2 (3 * X)) 1).trans (L15.clog_le_logScale hX₁ (by omega) h3X)
  have hsaving : (36 * C) * logScale X ^ (B + 2) ≤ (X : ℝ) ^ e := by
    have hpow : logScale X ^ (B + 2) ≤ logScale X ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL hM
    calc
      _ ≤ (36 * C) * logScale X ^ M := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by simpa only [abs_of_pos (by positivity : 0 < 36 * C), x, L, logScale] using hlog X hXl
  calc
    _ ≤ C * ((Nat.log 2 (3 * X) : ℝ) + 1) ^ 2 * (X : ℝ) ^ (1 - e) := by
      simpa only [one_pow, mul_one, narrowToWide] using hbound
    _ ≤ (36 * C) * logScale X ^ 2 * (X : ℝ) ^ (1 - e) := by
      calc
        _ ≤ C * (6 * logScale X) ^ 2 * (X : ℝ) ^ (1 - e) := by
          gcongr
        _ = _ := by ring
    _ = ((36 * C) * logScale X ^ (B + 2)) * ((X : ℝ) ^ (1 - e) * logScale X ^ (-B)) := by
      rw [Real.rpow_add hL₀, Real.rpow_two, Real.rpow_neg hL₀.le]
      field_simp [(Real.rpow_pos_of_pos hL₀ B).ne']
    _ ≤ (X : ℝ) ^ e * ((X : ℝ) ^ (1 - e) * logScale X ^ (-B)) :=
      mul_le_mul_of_nonneg_right hsaving (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hx, show e + (1 - e) = 1 by ring, Real.rpow_one]

#print axioms eventually_singleFree_pointwise
#print axioms eventually_singleFree_square

end

end GoldbachT12.B1
