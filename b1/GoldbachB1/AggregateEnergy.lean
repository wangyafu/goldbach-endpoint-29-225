import GoldbachB1.LayerEnergy
import GoldbachT12.Endpoint.LocalEndpoint

/-! A finite family of guarded rows can use different growth constants and
logarithmic budgets. Their bounds imply one common L23 estimate. -/

open Filter Finset MeasureTheory
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L15

theorem eventually_energy_of_row_mixed {ι : Type*} [Fintype ι] [Nonempty ι]
    (T : ℕ → Finset ℤ) (F W : ℕ → ι → Torus → ℂ)
    (hF : ∀ X i, MemLp (F X i) 2 haar) (hW : ∀ X i, MemLp (W X i) 2 haar)
    (hInterval : ∀ X n, n ∈ T X → (X : ℤ) ≤ n ∧ n ≤ 2 * X)
    {t K m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (hGap : ∀ᶠ X : ℕ in atTop, ∀ n ∈ T X, coefficientGap univ (F X) (W X) n ≤ -m * X)
    (hWhole : ∀ᶠ X : ℕ in atTop, ∀ i, mixedIntegral Set.univ (F X i) (W X i) ≤ K * X * logScale X ^ 2)
    (hRows : ∀ i, ∃ C B c : ℝ, 2 ≤ C ∧ 0 < B ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, growthWindow X c k → ∀ A : Finset ℤ, ∀ hA : A.Nonempty,
        (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2 * X) →
        (tupleProbability hA k).squareMass ≤ (X : ℝ) ^ (-t) *
          logScale X ^ (-(rowThresholdExponent C + 1 + 10 * (k : ℝ))) →
        mixedIntegral (S (tupleProbability hA k) ((logScale X ^ (-5 : ℝ)) ^ k))
          (F X i) (W X i) ≤ B * X / logScale X) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k →
      ∀ A : Finset ℤ, A.Nonempty → A ⊆ T X → energyLower t (C + 10 * (k : ℝ)) X k A := by
  choose C B c hC hB hc hRow using hRows
  let C₀ := ∑ i, C i
  let B₀ := ∑ i, B i
  let c₀ := (univ : Finset ι).inf' univ_nonempty c
  let P := rowThresholdExponent C₀ + 1
  let Q := (Fintype.card ι : ℝ) * (B₀ + K)
  have hc₀ : 0 < c₀ := by
    obtain ⟨i, _, he⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset ι).Nonempty) c
    change 0 < (univ : Finset ι).inf' univ_nonempty c
    rw [he]
    exact hc i
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun i _ ↦ by linarith [hC i]
  have hP : 0 ≤ P := by unfold P rowThresholdExponent; linarith
  refine ⟨c₀, P, hc₀, hP, ?_⟩
  filter_upwards [hGap, hWhole, eventually_all.mpr hRow, eventually_ge_atTop (1 : ℕ),
    tendsto_logScale.eventually_ge_atTop (Q / m + 1), tendsto_logScale.eventually_ge_atTop (Real.exp 1)] with
    X hGap hWhole hRow hX hLarge hLexp
  intro k hk hk₀ A hA hAT
  have hBig : Q < m * logScale X := by
    have h := (show Q / m < Q / m + 1 by linarith).trans_le hLarge
    simpa only [mul_comm (logScale (X : ℝ)) m] using (div_lt_iff₀ hm).mp h
  have hLog : 1 ≤ Real.log (logScale X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLexp
  have hRate : 0 ≤ Real.log X * Real.log (Real.log (logScale X)) / (Real.log (logScale X)) ^ 2 := by
    have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
    exact div_nonneg (mul_nonneg (Real.log_nonneg hx) (Real.log_nonneg hLog)) (sq_nonneg _)
  refine l23_energy_of_mixed_bounds hX hA hk (F X) (W X) (hF X) (hW X) hK hBig
    (fun n hn ↦ hGap n (hAT hn)) hWhole ?_
  intro hmass i
  have hcᵢ : c₀ ≤ c i := inf'_le c (mem_univ i)
  have hkᵢ : growthWindow X (c i) k := hk₀.trans (by
    simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_right hcᵢ hRate)
  have hCᵢ : C i ≤ C₀ := single_le_sum (fun j _ ↦ show 0 ≤ C j by linarith [hC j]) (mem_univ i)
  have hBᵢ : B i ≤ B₀ := single_le_sum (fun j _ ↦ (hB j).le) (mem_univ i)
  have hdecay : logScale X ^ (-(P + 10 * (k : ℝ))) ≤
      logScale X ^ (-(rowThresholdExponent (C i) + 1 + 10 * (k : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX) (by unfold P rowThresholdExponent; linarith)
  have hmassᵢ := hmass.trans (mul_le_mul_of_nonneg_left hdecay (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  calc
    _ ≤ B i * X / logScale X := hRow i k hkᵢ A hA (fun n hn ↦ hInterval X n (hAT hn)) hmassᵢ
    _ ≤ B₀ * X / logScale X := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBᵢ (Nat.cast_nonneg X)) (zero_le_one.trans (logScale_one_le hX))

#print axioms eventually_energy_of_row_mixed

end GoldbachT12.B1
