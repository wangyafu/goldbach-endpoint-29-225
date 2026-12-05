import GoldbachB1.DS6Spectrum
import GoldbachB1.FareyCharts
import GoldbachB1.PrefixSpectrumLogBudget
import GoldbachB1.PrefixSpectrumPower
import Goldbach.DoubleSieve6PiecesGrid

/-! Apply L11 and L20 to the upstream DS6 prime boxes after freezing prefixes. -/

open Filter Goldbach Goldbach.DS5Plan Goldbach.DS6.Pieces

namespace GoldbachT12.B1

theorem ds6_primeBox_prefixScale_spectrum (H : DirichletLZerosOnLine)
    {a t' t σ r s θ ρ ρ' B : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 400) (ha : 2000 * r ≤ a) (ha' : a < 1 / 6)
    (hσ : 2000 * r ≤ σ) (hρ' : 2 * r ≤ ρ') (hs : 0 ≤ s) (hsr : 2 * s < r / 4)
    (hat : a + 2 * s < t') (htt : t' + 2 * θ < t) (hθ : θ ≤ 1 / 2)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 2) (hheight : θ + ρ' < ρ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ θ →
      ∀ (narrow : NarrowFareyChart X) (b : TwoSmoothBox) (p : ProbabilityWeight) {η : ℝ},
        p.HasSpanAtMost ((X : ℝ) * logScale X ^ B) →
        p.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 → 0 < η → η ≤ 1 →
        η⁻¹ ≤ (X : ℝ) ^ ((1 - θ) * s) * logScale X ^ B →
        b ∈ primeBoxes (prefixScale X m) → FixedBox (prefixScale X m) b 64 →
        b.short ≤ (prefixScale X m : ℝ) ^ (1 / 8 + a / 4 - σ) →
        L15.squareIntegral (S' p η ρ narrow.toFareyChart)
          (fun α ↦ circleBoxSum (prefixScale X m) b (m • α)) ≤
          C * (X : ℝ) ^ (1 - ((3 * r / 4 - s) / 2) * (1 - θ)) := by
  have htwist : HasMaskedTwists primeBoxes :=
    ds5_prime_residual_twists H 1 primeBoxes one_pos (fun _ _ _ hb ↦ by simpa [primeBoxes] using hb)
  have ht' : 0 ≤ t' := by linarith only [hr, ha, hs, hat]
  have hρ'₀ : 0 ≤ ρ' := by linarith only [hr, hρ']
  obtain ⟨D, hD, hboxes⟩ := ds6_box_prefix_probability_spectrum H (t := t') (B := B + 1)
    hr hr' ha ha' hσ hρ' hs hsr hat (by norm_num : (1 : ℝ) ≤ 64) (by linarith) htwist
  obtain ⟨N, hboxes'⟩ := eventually_atTop.mp hboxes
  refine ⟨2 * D, by positivity, ?_⟩
  filter_upwards [eventually_prefixScale_atTop (show θ < 1 by linarith) (max N 3),
    eventually_prefixSpectrum_mass ht' htt, eventually_prefixSpectrum_height hρ'₀ hρ hρ₁ hheight,
    eventually_prefixSpectrum_logBudget hθ (zero_le_one.trans hB) hs le_rfl,
    eventually_ge_atTop (1 : ℕ)] with X hYlarge hmass hcut hlogs hX
  intro m hm hmθ narrow b p η hspan hp hη hη₁ hηX hfamily hfix hshort
  let Y' := prefixScale X m
  have hy := hYlarge m hm hmθ
  have hyN : N ≤ Y' := (le_max_left _ _).trans hy
  have hy₁ : 1 ≤ Y' := (show 1 ≤ 3 by decide).trans ((le_max_right _ _).trans hy)
  obtain ⟨hfr, hroot⟩ := hcut m hm hmθ
  obtain ⟨hspan', hη'⟩ := hlogs m hm hmθ η ((X : ℝ) * logScale X ^ B) hη hηX le_rfl
  have hmY := (prefixScale_bounds hX hm hmθ).1
  have hsav : 0 ≤ (3 * r / 4 - s) / 2 := by linarith only [hr, hsr]
  calc
    _ ≤ (m : ℝ) * (D * (Y' : ℝ) ^ (1 - (3 * r / 4 - s) / 2)) :=
      hboxes' Y' hyN hm hmY narrow (wideFareyChart Y' hy₁) b p η ρ _ hspan hspan'
        (hmass m hm hmθ η p.squareMass hη hp) hη hη' hη₁ hroot hfr hfamily hfix hshort
    _ = D * ((m : ℝ) * (Y' : ℝ) ^ (1 - (3 * r / 4 - s) / 2)) := by ring
    _ ≤ D * (2 * (X : ℝ) ^ (1 - ((3 * r / 4 - s) / 2) * (1 - θ))) :=
      mul_le_mul_of_nonneg_left (prefixScale_restore_saving hX hm (by linarith) hsav hmθ) hD.le
    _ = _ := by ring

#print axioms ds6_primeBox_prefixScale_spectrum

end GoldbachT12.B1
