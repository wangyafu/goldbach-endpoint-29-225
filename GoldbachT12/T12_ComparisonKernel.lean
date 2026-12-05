import GoldbachT12.Comparison.Quantiles

/-! T12, section 2: seven residuals, nonprime-pair sign, and the terminal mean charge. -/

open scoped BigOperators

namespace GoldbachT12.T12

noncomputable section

variable {α : Type*}

def numeratorResidual (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (x : α) : ℕ → ℤ
  | 0 => by classical exact if prime x then (Q:ℤ) else 0
  | 1 => max (D 1 x - numeratorResidual prime Q D x 0) 0
  | j+2 => max (numeratorResidual prime Q D x j - D (j+2) x) 0

theorem numeratorResidual_nonneg (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (x : α) (j : ℕ) :
    0 ≤ numeratorResidual prime Q D x j := by
  cases j with
  | zero => unfold numeratorResidual; split <;> simp
  | succ j => cases j <;> exact le_max_right _ _

def residualCode (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (j : ℕ) (x : α) : ℕ :=
  (numeratorResidual prime Q D x j).toNat

private theorem cast_int_max (a b : ℤ) : ((max a b : ℤ):ℝ) = max (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]

theorem residualCode_eq (prime : α → Prop) (Q : ℕ) (hQ : 0 < Q) (D : ℕ → α → ℤ) (x : α) (j : ℕ) :
    residual (primeIndicator prime) (fun i y ↦ (D i y:ℝ)/Q) x j = (residualCode prime Q D j x : ℝ)/Q := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hbase : primeIndicator prime x = (numeratorResidual prime Q D x 0 : ℝ)/Q := by
    classical
    by_cases hx : prime x <;> simp [primeIndicator, numeratorResidual, hx, hp.ne']
  have hcode (j : ℕ) : (residualCode prime Q D j x : ℝ) = (numeratorResidual prime Q D x j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (numeratorResidual_nonneg prime Q D x j)
  rw [hcode]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact hbase
    | 1 =>
      rw [residual, hbase]
      change _ = ((max (D 1 x - numeratorResidual prime Q D x 0) 0 : ℤ) : ℝ) / Q
      rw [cast_int_max, Int.cast_sub, Int.cast_zero]
      simpa only [sub_div, zero_div] using (max_div_div_right hp.le (D 1 x - numeratorResidual prime Q D x 0 : ℝ) 0)
    | j+2 =>
      rw [residual, ih j (by omega)]
      change _ = ((max (numeratorResidual prime Q D x j - D (j+2) x) 0 : ℤ) : ℝ) / Q
      rw [cast_int_max, Int.cast_sub, Int.cast_zero]
      simpa only [sub_div, zero_div] using
        (max_div_div_right hp.le (numeratorResidual prime Q D x j - D (j+2) x : ℝ) 0)

def comparisonKernel (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (a b : ℕ → ℝ) (H J : ℕ) (x y : α) : ℝ :=
  uncorrectedKernel (primeIndicator prime) (fun i z ↦ (D i z:ℝ)/Q) x y -
    terminalCharge (residualCode prime Q D 7) (residualCode prime Q D 6) a b H J Q x y

theorem comparisonKernel_nonprime_nonpos (prime : α → Prop) (Q : ℕ) (hQ : 0 < Q) (D : ℕ → α → ℤ)
    (a b : ℕ → ℝ) {H J : ℕ} {x y : α} (hx : residualCode prime Q D 7 x ≤ H)
    (hy : residualCode prime Q D 6 y ≤ J) (hxy : ¬ (prime x ∧ prime y)) :
    comparisonKernel prime Q D a b H J x y ≤ 0 := by
  unfold comparisonKernel
  apply sub_nonpos.mpr
  have h := uncorrectedKernel_nonprime_le prime (fun i z ↦ (D i z:ℝ)/Q) hxy
  rw [residualCode_eq prime Q hQ D x 7, residualCode_eq prime Q hQ D y 6] at h
  exact h.trans (product_le_terminalCharge _ _ _ _ (by exact_mod_cast hQ.ne') hx hy)

theorem comparisonKernel_mean_lower {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (a b : ℕ → ℝ) (H J : ℕ) {T : ℝ}
    (hT : totalMass w ≤ T)
    (ha : ∀ s < H, layerMass w (residualCode prime Q D 7) s ≤ a s)
    (hb : ∀ v < J, layerMass w (residualCode prime Q D 6) v ≤ b v) :
    pairMean w (uncorrectedKernel (primeIndicator prime) (fun i z ↦ (D i z:ℝ)/Q)) -
        ((Q:ℝ)^2)⁻¹ * (T * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J, min (a s) (b v)) ≤
      pairMean w (comparisonKernel prime Q D a b H J) := by
  change _ ≤ pairMean w (fun x y ↦ uncorrectedKernel (primeIndicator prime) (fun i z ↦ (D i z:ℝ)/Q) x y -
    terminalCharge (residualCode prime Q D 7) (residualCode prime Q D 6) a b H J Q x y)
  rw [pairMean_sub]
  exact sub_le_sub_left (terminalCharge_mean_le w hw _ _ a b hT H J Q ha hb) _

#print axioms residualCode_eq
#print axioms comparisonKernel_nonprime_nonpos
#print axioms comparisonKernel_mean_lower

end
end GoldbachT12.T12
