import GoldbachB1.LayerEnergy

/-! The tuple measure and threshold in the L23 energy argument satisfy the
same span and mass bounds as the scaled Schur estimate. -/

open Finset

namespace GoldbachT12.B1

open Endpoint L15

theorem tupleProbability_scaled_budget {X k : ℕ} {C t : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C)
    (hk : (k : ℝ) ≤ logScale X) {A : Finset ℤ} (hA : A.Nonempty)
    (hI : ∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2 * X) :
    let p := tupleProbability hA k
    let σ := (logScale X ^ (-5 : ℝ)) ^ k
    p.HasSpanAtMost ((X : ℝ) * logScale X ^ C) ∧
      ((p.squareMass ≤ (X : ℝ) ^ (-t) * logScale X ^ (-(rowThresholdExponent C + 1 + 10 * (k : ℝ)))) ↔
        p.squareMass ≤ (X : ℝ) ^ (-t) * logScale X ^ (-rowThresholdExponent C - 1) * σ ^ 2) := by
  let L := logScale X
  let p := tupleProbability hA k
  let σ := (L ^ (-5 : ℝ)) ^ k
  have hL := logScale_one_le hX
  have hLp := zero_lt_one.trans_le hL
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := tupleProbability_span hA k (a := X) (D := X) (fun n hn ↦ by
      obtain ⟨h₁, h₂⟩ := hI n hn
      exact ⟨h₁, by exact_mod_cast (show n - (X : ℤ) ≤ (X : ℤ) by omega)⟩)
    refine ⟨u, fun n hn ↦ (hu n hn).imp id (fun hh ↦ hh.trans ?_)⟩
    have hLC := Real.rpow_le_rpow_of_exponent_le hL hC
    rw [Real.rpow_one] at hLC
    rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (hk.trans hLC) (Nat.cast_nonneg X)
  · have hs : σ ^ 2 = L ^ (-10 * (k : ℝ)) := by
      dsimp only [σ]
      rw [← Real.rpow_natCast (L ^ (-5 : ℝ)) k, ← Real.rpow_mul hLp.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hLp.le]
      congr 1
      push_cast
      ring
    change (p.squareMass ≤ (X : ℝ) ^ (-t) * L ^ _) ↔ p.squareMass ≤ (X : ℝ) ^ (-t) * L ^ _ * σ ^ 2
    rw [hs, mul_assoc, ← Real.rpow_add hLp]
    have hExp : -(rowThresholdExponent C + 1 + 10 * (k : ℝ)) =
        -rowThresholdExponent C - 1 + -10 * (k : ℝ) := by ring
    rw [hExp]

#print axioms tupleProbability_scaled_budget

end GoldbachT12.B1
