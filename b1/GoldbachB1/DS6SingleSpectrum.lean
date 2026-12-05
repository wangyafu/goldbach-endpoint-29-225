import GoldbachB1.DS6SingleColumns
import GoldbachB1.SingleFreeSpectrum

/-! The strict Type I wall of the actual DS6 grid pays for the truncated prefix. -/

open Filter Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16 L22

noncomputable section

theorem singleColumnBranch_free_support (g : Grid) (hg : 0 < g.denominator)
    {k X Z : ℕ} (I : ℝ × ℝ) (hIl : 0 < I.1) (hIr : 0 < I.2)
    (hits : Finset (Finset (Fin (k + 1)) × ℝ)) (scale : ℂ) {z H r u : ℝ}
    (hH : H ≤ x X ^ r) (hu : knotExponent g g.typeILimit + r ≤ u)
    {m j d : ℕ} (hm : m ∈ Icc 1 (Y X)) (hj : j ∈ Ioc 0 (X / m)) (hd : d ∈ m.divisors)
    (hweight : singleFreeWeight (k := k) z H Z scale m d ≠ 0)
    (hwin : ∀ f ∈ singleSliceWindows g k I ∪ productComparisonWindows (singleRatioWalls g k) hits,
      f.Holds (j * m) (singlePrimeLabels k (j * m) d)) : (m : ℝ) ≤ x X ^ u := by
  have hm₀ := (mem_Icc.mp hm).1
  obtain ⟨hj₀, hjX⟩ := mem_Ioc.mp hj
  have hdm := Nat.dvd_of_mem_divisors hd
  have hn := Nat.mul_pos hj₀ hm₀
  have hnX := (Nat.le_div_iff_mul_le hm₀).mp hjX
  have hdn : d ∣ j * m := dvd_mul_of_dvd_right hdm j
  have hk : d.primeFactorsList.length = k := by
    by_contra h
    exact hweight (if_neg h)
  have hq : ((m / d : ℕ) : ℝ) ≤ H := by
    by_contra h
    exact hweight (by simp [singleFreeWeight, hk, singlePrefixFactor, h])
  have hslots f (hf : f ∈ singleSliceWindows g k I) := hwin f (mem_union_left _ hf)
  have h1 : 1 < j * m := by
    have hmem : outputLogWindow (k + 1) 1 true true ∈ singleSliceWindows g k I := by
      unfold singleSliceWindows
      exact mem_union_left _ (mem_insert_self _ _)
    have h1r : (1 : ℝ) < (j * m : ℕ) := by
      simpa only [outputLogWindow_holds hn zero_lt_one, if_true] using hslots _ hmem
    exact_mod_cast h1r
  have hgate := ((singleSliceWindows_holds g hg I hIl hIr h1 hdn hk).mp hslots).2
  have hd₀ := Nat.pos_of_dvd_of_pos hdm hm₀
  let wall := knotExponent g g.typeILimit
  have hw : 0 ≤ wall := by dsimp [wall, knotExponent]; positivity
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (hn.trans_le hnX)
  have hx₀ := zero_lt_one.trans_le hx
  have hdX : (d : ℝ) ≤ x X ^ wall := by
    rcases hgate with hnil | ⟨_, hb⟩
    · have hnil' := List.length_eq_zero_iff.mp (hk.trans hnil)
      have hdone := ((Nat.primeFactorsList_eq_nil d).mp hnil').resolve_left hd₀.ne'
      rw [hdone, Nat.cast_one]
      exact Real.one_le_rpow hx hw
    · have hbelow := (below_iff g hg (Nat.one_lt_cast.mpr h1) hd₀).mp hb
      exact hbelow.le.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hnX) hw)
  have hm_eq : (d : ℝ) * ((m / d : ℕ) : ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' hdm
  calc
    _ = (d : ℝ) * ((m / d : ℕ) : ℝ) := hm_eq.symm
    _ ≤ x X ^ wall * x X ^ r := mul_le_mul hdX (hq.trans hH) (Nat.cast_nonneg _) (by positivity)
    _ = x X ^ (wall + r) := (Real.rpow_add hx₀ wall r).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hu

theorem eventually_ds6Single_freeSpectrum (g : Grid) (hg : 0 < g.denominator) (D : Table) (hD : D.Valid)
    (k : ℕ) (hits : Finset (Finset (Fin (k + 1)) × ℝ))
    {u r t ρ s B : ℝ} (hu : u ≤ 1) (hwall : knotExponent g g.typeILimit + r ≤ u)
    (hut : 2 * u < 1 + t) (ht : 0 < t) (hρ : 0 < ρ) (hsρ : s < ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ (I : ℝ × ℝ), 0 < I.1 → 0 < I.2 → ∀ (z H : ℝ) (Z : ℕ), H ≤ x X ^ r →
      ∀ (chart : NarrowFareyChart X) (p : ProbabilityWeight) {σ : ℝ},
        0 < σ → p.HasSpanAtMost ((X : ℝ) ^ 2) →
        (σ ^ 2)⁻¹ ≤ (X : ℝ) ^ s → (σ ^ 2)⁻¹ * p.squareMass ≤ (X : ℝ) ^ (-t) →
        L15.squareIntegral (S' p σ ρ chart.toFareyChart)
          (finiteTransform X (productFreePart (singleColumnBranch g D X k I hits) z H Z)) ≤
            (X : ℝ) * logScale X ^ (-B) := by
  let scale X := (singleColumnBranch g D X k (1, 2) hits).scale
  let W (I : ℝ × ℝ) (_ : ℕ) := singleSliceWindows g k I ∪ productComparisonWindows (singleRatioWalls g k) hits
  have hscale : ∀ᶠ X : ℕ in atTop, ‖scale X‖ ≤ coefficientBudget D * logScale X :=
    (eventually_ge_atTop (1 : ℕ)).mono fun X hX ↦ singleColumnBranch_scale_le g D hD hX k (1, 2) hits
  filter_upwards [eventually_singleFree_square W scale (B := B) hu hut ht hρ hsρ
    (coefficientBudget_pos D).le hscale] with X hX
  intro I hIl hIr z H Z hH
  exact hX I z H Z (fun _ hm _ hj _ hd ↦ singleColumnBranch_free_support g hg I hIl hIr hits
    _ hH hwall hm hj hd)

#print axioms singleColumnBranch_free_support
#print axioms eventually_ds6Single_freeSpectrum

end

end GoldbachT12.B1
