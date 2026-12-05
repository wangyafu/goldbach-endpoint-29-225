import GoldbachT12.Core
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Int.GCD

/-! Explicit analytic inputs for the Goldbach endpoint argument, with the common definitions from `Core`. -/

open scoped BigOperators

namespace GoldbachT12

/-- The all-moduli zero-line and nonvanishing formulations exported by `grh-compact`. -/
structure DirichletGRHInput : Prop where
  zerosOnLine : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
  nonvanishingRightOfHalf : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

noncomputable def realPhase (x : ℝ) : ℂ := phase 1 (x : Torus)

noncomputable def dyadic (M : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun m ↦ M < (m : ℝ))

/-- `inversePhase m n R h` is `e((m + n / R)/h)` with the inverse taken modulo `h`. -/
noncomputable def inversePhase (m n R : ℤ) (h : ℕ) : ℂ :=
  realPhase (((m + n * Int.gcdA R h : ℤ) : ℝ) / h)

/-- Classical Kloosterman sum with its second argument twisted by `R⁻¹ mod h`. -/
noncomputable def kloostermanTwist (m n : ℤ) (R h : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range h).filter (fun x ↦ Nat.Coprime x h),
    inversePhase (m * x) n ((R : ℤ) * x) h

noncomputable def compactC6Norm (w : ℝ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range 7, sSup (Set.range fun x ↦ ‖iteratedDeriv j w x‖)

noncomputable def spectralDiagonalBound (R : ℕ) (M U : ℝ) (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ m ∈ dyadic M, ‖a m‖ ^ 2) + (M * U) ^ (1 / 4 : ℝ) / Real.sqrt R *
    Real.sqrt (∑ m ∈ dyadic M, ∑ n ∈ dyadic M,
      ‖a m * a n‖ * Real.sqrt (Nat.gcd R (Nat.gcd m n)))

noncomputable def partials : List (Fin 5) → ((Fin 5 → ℝ) → ℂ) → (Fin 5 → ℝ) → ℂ
  | [], g => g
  | i :: is, g => fun x ↦ fderiv ℝ (partials is g) x (Pi.single i 1)

noncomputable def lichtmanNormSq (N R S₀ : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊N / (h : ℝ)⌋₊, ∑ r ∈ dyadic R, ∑ s ∈ dyadic S₀, ‖b (n * h) r s‖ ^ 2

noncomputable def lichtmanBoundSq (a : ℤ) (C D N R S₀ : ℝ)
    (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  let θ : ℝ := 7 / 32
  let A : ℝ := a.natAbs
  (∑ h ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
      (fun h ↦ ∀ p ∈ h.primeFactors, p ∣ a.natAbs),
    (A * h) ^ θ * (C * S₀ * (N / h + R * S₀) * (C + D * R) + A * N * R * S₀) *
      lichtmanNormSq N R S₀ b h) +
  (C * S₀ * (C * D * Real.sqrt R) ^ (2 * θ) * (N + R * S₀) ^ (1 - θ) *
      (C + D * R) ^ (1 - 2 * θ) + D^2 * N * R) * lichtmanNormSq N R S₀ b 1

noncomputable def lichtmanSum (a : ℤ) (C D N R S₀ : ℝ)
    (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S₀).filter (Nat.Coprime r), ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
    b n r s * ∑ c ∈ dyadic C, ∑ d ∈ (dyadic D).filter (fun d ↦ Nat.Coprime (r * d) (s * c)),
      g ![(c : ℝ), (d : ℝ), (n : ℝ), (r : ℝ), (s : ℝ)] *
        inversePhase 0 (a * n) (r * d : ℕ) (s * c)

/-- Spectral inputs at the point where their classical exponential sums enter the proof. -/
structure SpectralInputs : Prop where
  /-- L08's two-frequency consequence of the fixed-level spectral large sieve and trace formula. -/
  pascadiTwoFrequency : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (R : ℕ) (M J H U : ℝ) (a b : ℕ → ℂ) (sgn : ℤ) (w : ℝ → ℂ),
      1 ≤ R → 1 / 2 ≤ M → 1 / 2 ≤ J → 1 ≤ H → 1 ≤ U →
      M * J ≤ (H * Real.sqrt R)^2 → (sgn = 1 ∨ sgn = -1) → ContDiff ℝ ⊤ w →
      Function.support w ⊆ Set.Icc (1 / 2) (5 / 2) →
      ‖∑ m ∈ dyadic M, ∑ j ∈ dyadic J, a m * b j *
        ∑ h ∈ (Finset.Icc 1 ⌊(5 / 2) * H⌋₊).filter (fun h ↦ Nat.Coprime h R),
          w (h / H) * kloostermanTwist m (sgn * j) R h‖ ≤
        K * (2 + R * H * M * J * U) ^ ε * compactC6Norm w * (H * Real.sqrt R) *
          Real.sqrt (1 + J / R) * Real.sqrt (∑ j ∈ dyadic J, ‖b j‖^2) *
          (1 + H^2 / (M * U)) ^ (7 / 64 : ℝ) * spectralDiagonalBound R M U a
  /-- Lichtman–Drappeau v1, Theorem 1.8, with `q₀ = 1` and total loss `ε`. -/
  lichtmanDrappeau : ∀ (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (derivativeBound : List (Fin 5) → ℝ), ∃ K : ℝ, 0 < K ∧
    ∀ (a : ℤ) (C D N R S₀ : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ),
      a ≠ 0 → 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S₀ → ContDiff ℝ ⊤ g →
      HasCompactSupport g →
      Function.support g ⊆ {x | (∀ i, 0 < x i) ∧ x 0 ∈ Set.Ioc C (2 * C) ∧
                                 x 1 ∈ Set.Ioc D (2 * D)} →
      (∀ (is : List (Fin 5)) (x : Fin 5 → ℝ), (∀ i, 0 < x i) →
        ‖partials is g x‖ ≤ derivativeBound is *
          (is.map (fun i ↦ (x i)⁻¹)).prod ^ (1 - η)) →
      ‖lichtmanSum a C D N R S₀ b g‖ ≤
        K * ((a.natAbs : ℝ) * C * D * N * R * S₀) ^ ε *
          Real.sqrt (lichtmanBoundSq a C D N R S₀ b)

open scoped ArithmeticFunction.Moebius in
noncomputable def moebiusReal (q : ℕ) : ℝ := (μ q : ℤ)

noncomputable def ramanujanSum (q n : ℕ) : ℝ :=
  ∑ d ∈ (q.gcd n).divisors, (d : ℝ) * moebiusReal (q / d)

noncomputable def ramanujanModel (R n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, moebiusReal q * ramanujanSum q n / q.totient

noncomputable def truncatedSingularSeries (R n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, (moebiusReal q)^2 * ramanujanSum q n / (q.totient : ℝ)^2

noncomputable def unitModel (d n : ℕ) : ℝ := if Nat.Coprime n d then (d : ℝ) / d.totient else 0

noncomputable def modelFourier (N : ℕ) (w : ℕ → ℝ) (α : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * phase n α

noncomputable def profileBV (N : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  |ρ N| + ∑ n ∈ Finset.Ico 1 N, |ρ (n + 1) - ρ n|

/-- The model estimates used from Droll v1, Lemma 2.3. -/
structure DrollModelInputs : Prop where
  singularSeriesLower : ∀ R n : ℕ, 2 ≤ R → 2 ≤ n → Even n →
    1 ≤ truncatedSingularSeries R n
  modelSecondMoment : ∃ K : ℝ, 0 < K ∧ ∀ X R : ℕ, 3 ≤ X → 1 ≤ R →
    (∑ n ∈ Finset.Icc 1 (2 * X), (ramanujanModel R n)^2) ≤
      K * ((X : ℝ) * logScale X + (R : ℝ)^2 * Real.log (2 * R)^4)
  majorArc : ∃ K : ℝ, 0 < K ∧ ∀ (R q N : ℕ) (a : ℤ) (β : ℝ),
    1 ≤ R → 1 ≤ q → Nat.Coprime a.natAbs q → |β| ≤ 1 / (2 * q * R) →
    ‖modelFourier N (ramanujanModel R) (((a : ℝ) / q + β : ℝ) : Torus) -
        (if q ≤ R then (moebiusReal q / q.totient : ℝ) else 0 : ℝ) •
          modelFourier N (fun _ ↦ 1) (β : Torus)‖ ≤
      K * Real.log (2 * R)^2 * (q + (R + q) * (1 + Real.log q))
  stepCenterEnvelope : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (X R d : ℕ) (chart : NarrowFareyChart X) (ρ : ℕ → ℝ) (α : Torus),
      3 ≤ X → 1 ≤ R → 2 * R ≤ Nat.sqrt X → 1 ≤ d → d ≤ X →
      ‖modelFourier (2 * X) (fun n ↦ ρ n * (unitModel d n - ramanujanModel R n)) α‖ ≤
        K * profileBV (2 * X) ρ * (X : ℝ) ^ ε * X / chart.toFareyChart.height α

#print axioms DirichletGRHInput
#print axioms SpectralInputs
#print axioms DrollModelInputs

end GoldbachT12
