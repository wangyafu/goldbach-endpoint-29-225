import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Shared Fourier, Farey, and additive-energy definitions. -/

open scoped BigOperators

namespace GoldbachT12

abbrev Torus := UnitAddCircle

noncomputable abbrev haar : MeasureTheory.Measure Torus := AddCircle.haarAddCircle

noncomputable def logScale (X : ℝ) : ℝ := 1 + Real.log (2 * X)

/-- The character `α ↦ exp(2π i n α)` on `ℝ/ℤ`. -/
noncomputable def phase (n : ℤ) (α : Torus) : ℂ := fourier n α

theorem norm_phase (n : ℤ) (α : Torus) : ‖phase n α‖ = 1 := by
  rw [phase, fourier_apply]
  exact Circle.norm_coe _

theorem phase_add (a b : ℤ) (α : Torus) : phase (a + b) α = phase a α * phase b α :=
  fourier_add

/-- The Fourier polynomial associated to finitely many real coefficients. -/
noncomputable def fourierSum (s : Finset ℤ) (f : ℤ → ℝ) (α : Torus) : ℂ :=
  ∑ n ∈ s, (f n : ℂ) * phase n α

noncomputable def setFourier (A : Finset ℤ) (α : Torus) : ℂ :=
  ∑ n ∈ A, phase n α

structure ProbabilityWeight where
  coeff : ℤ →₀ ℝ
  nonneg : ∀ n, 0 ≤ coeff n
  mass_one : ∑ n ∈ coeff.support, coeff n = 1

namespace ProbabilityWeight

noncomputable def fourier (p : ProbabilityWeight) : Torus → ℂ :=
  fourierSum p.coeff.support p.coeff

noncomputable def squareMass (p : ProbabilityWeight) : ℝ :=
  ∑ n ∈ p.coeff.support, (p.coeff n)^2

/-- An integer interval containing the support with the stated real bound on its span. -/
def HasSpanAtMost (p : ProbabilityWeight) (D : ℝ) : Prop :=
  ∃ m : ℤ, ∀ n ∈ p.coeff.support, m ≤ n ∧ ((n - m : ℤ) : ℝ) ≤ D

end ProbabilityWeight

/-- Measurable chart data common to both choices of Farey arcs. -/
structure FareyChart (X : ℕ) where
  numerator : Torus → ℤ
  denominator : Torus → ℕ
  offset : Torus → ℝ
  numerator_measurable : Measurable numerator
  denominator_measurable : Measurable denominator
  offset_measurable : Measurable offset
  denominator_pos : ∀ α, 0 < denominator α
  denominator_le : ∀ α, denominator α ≤ Nat.sqrt X
  reduced : ∀ α, Nat.Coprime (numerator α).natAbs (denominator α)
  represents : ∀ α, (((numerator α : ℝ) / (denominator α : ℝ) + offset α : ℝ) : Torus) = α

structure WideFareyChart (X : ℕ) extends FareyChart X where
  offset_le : ∀ α, |offset α| ≤ 2 / ((denominator α : ℝ) * Real.sqrt X)

structure NarrowFareyChart (X : ℕ) extends FareyChart X where
  offset_le : ∀ α, |offset α| ≤ 1 / ((denominator α : ℝ) * ((Nat.sqrt X : ℝ) + 1))

noncomputable def FareyChart.height {X : ℕ} (chart : FareyChart X) (α : Torus) : ℝ :=
  (chart.denominator α : ℝ) * (1 + (X : ℝ) * |chart.offset α|)

def S (p : ProbabilityWeight) (σ : ℝ) : Set Torus := {α | σ ≤ ‖p.fourier α‖}

noncomputable def S' {X : ℕ} (p : ProbabilityWeight) (σ ρ : ℝ) (chart : FareyChart X) : Set Torus :=
  S p σ ∩ {α | (X : ℝ) ^ ρ ≤ chart.height α}

def setSpectrum (A : Finset ℤ) (η : ℝ) : Set Torus := {α | η * A.card ≤ ‖setFourier A α‖}

/-- Counts ordered pairs of `k`-tuples in `A` with equal sums. -/
noncomputable def additiveEnergy (k : ℕ) (A : Finset ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun pair : (Fin k → A) × (Fin k → A) ↦
    (∑ i, (pair.1 i : ℤ)) = ∑ i, (pair.2 i : ℤ))).card

#print axioms norm_phase
#print axioms phase_add
#print axioms ProbabilityWeight
#print axioms WideFareyChart
#print axioms NarrowFareyChart
#print axioms S
#print axioms S'
#print axioms additiveEnergy

end GoldbachT12
