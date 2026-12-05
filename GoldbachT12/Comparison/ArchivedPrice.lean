import GoldbachT12.T12_ComparisonKernel

/-! The exact arithmetic at the end of the archived T12 certificate. The model-mean
enclosures themselves are hypotheses of the transfer theorem below. -/

namespace GoldbachT12.T12

def endpointExponent : ℚ := 3087 / 25000

def archivedOutwardMean : ℚ :=
  20102374671351573917950054736221063208057968239100371741236251 /
    200000000000000000000000000000000000000000000000000000000000000000

def archivedCorrelatedMean : ℚ :=
  20309927039261706783892165077180451425514481184177397280644829 /
    200000000000000000000000000000000000000000000000000000000000000000

def archivedTerminalCharge : ℚ :=
  3139157219422069131553857980588333889416037948683014309345251 /
    200000000000000000000000000000000000000000000000000000000000000000

def archivedHaloAllowance : ℚ := 1 / 1000000000000

def certifiedMargin : ℚ := 1 / 100000

theorem endpointExponent_degree : 8*endpointExponent < 1 ∧ 1 < 9*endpointExponent := by
  norm_num [endpointExponent]

theorem archivedPrice_arithmetic :
    certifiedMargin < archivedOutwardMean - archivedTerminalCharge - archivedHaloAllowance ∧
    certifiedMargin < archivedCorrelatedMean - archivedTerminalCharge - archivedHaloAllowance := by
  norm_num [certifiedMargin, archivedOutwardMean, archivedCorrelatedMean, archivedTerminalCharge, archivedHaloAllowance]

theorem comparisonKernel_positive_mean_of_archived_bounds {α : Type*} [Fintype α] (w : α → ℝ)
    (prime : α → Prop) (Q : ℕ) (D : ℕ → α → ℤ) (a b : ℕ → ℝ) (H J : ℕ)
    (hmean : (archivedOutwardMean:ℝ) ≤
      pairMean w (uncorrectedKernel (primeIndicator prime) (fun i z ↦ (D i z:ℝ)/Q)))
    (hcharge : pairMean w (terminalCharge (residualCode prime Q D 7) (residualCode prime Q D 6) a b H J Q)
      ≤ (archivedTerminalCharge:ℝ)) :
    (certifiedMargin:ℝ) < pairMean w (comparisonKernel prime Q D a b H J) - (archivedHaloAllowance:ℝ) := by
  have hm := archivedPrice_arithmetic.1
  have hp : (certifiedMargin:ℝ) < (archivedOutwardMean:ℝ) - (archivedTerminalCharge:ℝ) - (archivedHaloAllowance:ℝ) :=
    by exact_mod_cast hm
  change _ < pairMean w (fun x y ↦ uncorrectedKernel (primeIndicator prime) (fun i z ↦ (D i z:ℝ)/Q) x y -
    terminalCharge (residualCode prime Q D 7) (residualCode prime Q D 6) a b H J Q x y) - _
  rw [pairMean_sub]
  exact hp.trans_le (sub_le_sub_right (sub_le_sub hmean hcharge) _)

#print axioms endpointExponent_degree
#print axioms archivedPrice_arithmetic
#print axioms comparisonKernel_positive_mean_of_archived_bounds

end GoldbachT12.T12
