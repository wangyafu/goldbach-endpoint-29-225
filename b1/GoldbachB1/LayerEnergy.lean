import GoldbachB1.MixedLayerAverage
import GoldbachT12.B1.SumEndpointModel

/-! The L23 energy deduction after passing uniform sharp-cut bounds through an exact average. -/

open Filter Finset MeasureTheory

namespace GoldbachT12.B1

open Endpoint L15

/-- Close the energy estimate for the actual Fourier weights once their
uniform sharp-cut estimates have been averaged. The number of cuts may grow
with `X`; only their absolute weights enter the mixed-integral estimates. -/
theorem l23_energy_of_mixed_bounds {ι : Type*} [Fintype ι] {X k : ℕ}
    (hX : 1 ≤ X) {A : Finset ℤ} (hA : A.Nonempty) (hk : 0 < k)
    (F W : ι → Torus → ℂ) (hF : ∀ i, MemLp (F i) 2 haar) (hW : ∀ i, MemLp (W i) 2 haar)
    {C t margin B K : ℝ} (hK : 0 ≤ K)
    (hLarge : (Fintype.card ι : ℝ) * (B + K) < margin * logScale X)
    (hgap : ∀ n ∈ A, coefficientGap univ F W n ≤ -margin * X)
    (hwhole : ∀ i, mixedIntegral Set.univ (F i) (W i) ≤ K * X * logScale X ^ 2)
    (hspectrum : (tupleProbability hA k).squareMass ≤ (X : ℝ) ^ (-t) * logScale X ^ (-(C + 10 * (k : ℝ))) →
      ∀ i, mixedIntegral (S (tupleProbability hA k) ((logScale X ^ (-5 : ℝ)) ^ k)) (F i) (W i) ≤
        B * X / logScale X) :
    energyLower t (C + 10 * (k : ℝ)) X k A := by
  let L := logScale X
  let J : ℝ := Fintype.card ι
  let η := L ^ (-5 : ℝ)
  have hη : 0 ≤ η := Real.rpow_nonneg (zero_le_one.trans (logScale_one_le hX)) _
  have hL : 0 < L := zero_lt_one.trans_le (logScale_one_le hX)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hηL : η * L ^ 2 ≤ L⁻¹ := by
    dsimp only [η]
    rw [← Real.rpow_natCast L 2, Nat.cast_ofNat, ← Real.rpow_add hL, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX) (by norm_num)
  have hg : J * B * X / L + η * (J * (K * X * L ^ 2)) < margin * X := by
    calc
      _ ≤ J * B * X / L + (J * (K * X)) * L⁻¹ := by
        apply add_le_add_right
        have hh := mul_le_mul_of_nonneg_left hηL (show 0 ≤ J * (K * X) by dsimp only [J]; positivity)
        nlinarith only [hh]
      _ = (J * (B + K) / L) * X := by ring
      _ < _ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hL).mpr hLarge) hXr
  have hwholeSum : ∑ i, mixedIntegral Set.univ (F i) (W i) ≤ J * (K * X * L ^ 2) := by
    simpa only [sum_const, nsmul_eq_mul, card_univ, J] using
      (sum_le_sum (s := (univ : Finset ι)) (fun i _ ↦ hwhole i))
  have hspectrumSum (hsmall : (tupleProbability hA k).squareMass ≤
      (X : ℝ) ^ (-t) * L ^ (-(C + 10 * (k : ℝ)))) :
      ∑ i, mixedIntegral (S (tupleProbability hA k) (η ^ k)) (F i) (W i) ≤ J * B * X / L := by
    have hh := sum_le_sum (s := (univ : Finset ι)) (fun i _ ↦ hspectrum hsmall i)
    rw [sum_const, nsmul_eq_mul, card_univ] at hh
    exact hh.trans_eq (by dsimp only [J]; ring)
  have hResult := energy_of_comparison (ι := ι) univ F W (fun i _ ↦ hF i) (fun i _ ↦ hW i) A hA k hk
    hη (fun n hn ↦ by simpa only [neg_mul] using hgap n hn) hwholeSum hg hspectrumSum
  exact (by simpa only [energyLower, mul_assoc] using hResult.le)

#print axioms l23_energy_of_mixed_bounds

end GoldbachT12.B1
