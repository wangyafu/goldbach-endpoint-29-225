import GoldbachT12.Endpoint.LocalEndpoint
import GoldbachT12.Endpoint.Covering
import GoldbachT12.Endpoint.PhysicalComparison
import GoldbachT12.Endpoint.PrefixTransfer
import GoldbachT12.Endpoint.SpectrumTransfer
import GoldbachT12.Comparison.ArchiveInputs
import GoldbachT12.Interfaces

/-! The L17/L23 endpoint deduction and the explicit interface to the remaining analytic inputs. -/

open scoped BigOperators
open Filter

namespace GoldbachT12.Endpoint

noncomputable section

structure EndpointModel (ι : Type*) [Fintype ι] (t : ℝ) where
  d : ℕ
  slots : ℕ
  slots_pos : 0 < slots
  C : ℝ
  K : ℝ
  ρ : ℝ
  δ : ℝ
  e : ℝ
  A : ℝ
  s : ℝ
  r : ℝ
  margin : ℝ
  bsum : ℝ
  bdiff : ℝ
  C_large : 2 ≤ C
  long_budget : (2^(2*d)-1:ℕ)+3 ≤ 2*C
  K_large : 1 ≤ K
  count_budget : 9*(slots:ℝ) ≤ K
  s_lt_t : s < t
  t_pos : 0 < t
  δ_pos : 0 < δ
  envelope_low : 2*e+s < ρ
  envelope_mass : 2*e+s < t
  A_nonneg : 0 ≤ A
  s_pos : 0 < s
  r_pos : 0 < r
  margin_pos : 0 < margin
  bsum_pos : 0 < bsum
  bdiff_pos : 0 < bdiff
  sumModels : ∀ᶠ X : ℕ in atTop, ∀ j : Fin 4,
    Nonempty (LocalComparison ι d slots X C K ρ t δ e A s r margin (sumQuarter X bsum j))
  differenceModel : ∀ᶠ X : ℕ in atTop,
    Nonempty (LocalComparison ι d slots X C K ρ t δ e A s r margin (fewDifferences X bdiff))

def energyLower (t C : ℝ) (X k : ℕ) (A : Finset ℤ) : Prop :=
  (A.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C) ≤ (additiveEnergy k A:ℝ)

theorem l23_energy {ι : Type*} [Fintype ι] {t : ℝ} (m : EndpointModel ι t) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
        (A ⊆ fewSums X m.bsum → energyLower t (C+11*(k:ℝ)) X k A) ∧
        (A ⊆ sumQuarter X m.bsum 0 → energyLower t (C+10*(k:ℝ)) X k A) ∧
        (A ⊆ fewDifferences X m.bdiff → energyLower t (C+10*(k:ℝ)) X k A) := by
  obtain ⟨c,hc,h⟩ := l23_localEnergy ι m.d m.slots m.slots_pos m.C_large m.long_budget m.K_large m.count_budget
    m.s_lt_t m.t_pos m.δ_pos m.envelope_low m.envelope_mass m.A_nonneg m.s_pos m.r_pos m.margin_pos
  let C := L15.rowThresholdExponent m.C+1
  have hC : 0 < C := by unfold C L15.rowThresholdExponent; linarith [m.C_large]
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [h,m.sumModels,m.differenceModel,tendsto_logScale.eventually_ge_atTop 16] with X h hs hd hL
  intro k hk hg A hA
  have hlocal (j : Fin 4) (B : Finset ℤ) (hB : B ⊆ sumQuarter X m.bsum j) (hBn : B.Nonempty) :
      (B.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C-10*(k:ℝ)) ≤ (additiveEnergy k B:ℝ) := by
    obtain ⟨D⟩ := hs j
    have hl := h _ D k hk hg B hB hBn
    simpa only [C, neg_add, sub_eq_add_neg] using hl
  obtain ⟨D⟩ := hd
  refine ⟨?_,?_,?_⟩
  · intro hsub
    simpa only [energyLower, neg_add, sub_eq_add_neg] using sum_energy_extend hL hsub hA hlocal
  · intro hsub
    simpa only [energyLower, neg_add, sub_eq_add_neg] using hlocal 0 A hsub hA
  · intro hsub
    simpa only [energyLower, C, neg_add, sub_eq_add_neg, add_assoc] using h _ D k hk hg A hsub hA

theorem l17_fixedEnergy {ι : Type*} [Fintype ι] {t : ℝ} (m : EndpointModel ι t) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℤ, A.Nonempty → A ⊆ fewSums X m.bsum →
      energyLower t C X k A := by
  obtain ⟨c,hc,C,hC,h⟩ := l23_energy m
  refine ⟨C+11*(k:ℝ),by positivity,?_⟩
  filter_upwards [h,fixed_growthWindow hc k hk] with X h hg
  exact fun A hA ↦ (h k hk hg A hA).1

theorem endpoint_counts {ι : Type*} [Fintype ι] {t : ℝ} (m : EndpointModel ι t) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ((fewSums X m.bsum).card:ℝ) ≤ (X:ℝ)^t*logScale X^C ∧
      ((fewDifferences X m.bdiff).card:ℝ) ≤ (X:ℝ)^t*logScale X^C ∧
      ((classicalExceptions X).card:ℝ) ≤ D*(X:ℝ)^t*logScale X^C := by
  obtain ⟨c,hc,C,hC,h⟩ := l23_energy m
  let C₁ := C+11
  have hcounts : ∀ᶠ X : ℕ in atTop,
      ((fewSums X m.bsum).card:ℝ) ≤ (X:ℝ)^t*logScale X^C₁ ∧
      ((fewDifferences X m.bdiff).card:ℝ) ≤ (X:ℝ)^t*logScale X^C₁ := by
    filter_upwards [h,fixed_growthWindow hc 1 (by decide),eventually_ge_atTop (1:ℕ)] with X h hk hX
    have hp : 0 < (X:ℝ) := by exact_mod_cast hX
    constructor
    · refine local_count_of_energy _ hX _ _ (fun hn ↦ ?_)
      have ht := (h 1 (by decide) hk (fewSums X m.bsum) hn).1 (fun _ hn ↦ hn)
      simpa only [energyLower, C₁, Nat.cast_one, mul_one] using ht
    · refine (local_count_of_energy (fewDifferences X m.bdiff) hX (C+10) t (fun hn ↦ ?_)).trans ?_
      · have ht := (h 1 (by decide) hk (fewDifferences X m.bdiff) hn).2.2 (fun _ hn ↦ hn)
        simpa only [energyLower, Nat.cast_one, mul_one] using ht
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX) (by linarith))
          (Real.rpow_nonneg hp.le _)
  have hs : ∀ᶠ X : ℕ in atTop, ((fewSums X m.bsum).card:ℝ) ≤ (1:ℝ)*(X:ℝ)^t*logScale X^C₁ :=
    hcounts.mono fun X hx ↦ by simpa only [one_mul] using hx.1
  obtain ⟨D,hD,hclass⟩ := classicalExceptions_dyadic m.bsum_pos.le (show 0 ≤ C₁ by positivity) m.t_pos (by norm_num) hs
  refine ⟨C₁,D,by positivity,hD,?_⟩
  filter_upwards [hcounts,hclass] with X hX hX'
  exact ⟨hX.1,hX.2,hX'⟩

def T12Endpoint (t : ℝ) : Prop :=
  ∃ bsum bdiff c C D : ℝ, 0 < bsum ∧ 0 < bdiff ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ X : ℕ in atTop,
      ((fewSums X bsum).card:ℝ) ≤ (X:ℝ)^t*logScale X^C ∧
      ((fewDifferences X bdiff).card:ℝ) ≤ (X:ℝ)^t*logScale X^C ∧
      ((classicalExceptions X).card:ℝ) ≤ D*(X:ℝ)^t*logScale X^C) ∧
    (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
      (A ⊆ fewSums X bsum → energyLower t (C+11*(k:ℝ)) X k A) ∧
      (A ⊆ sumQuarter X bsum 0 → energyLower t (C+10*(k:ℝ)) X k A) ∧
      (A ⊆ fewDifferences X bdiff → energyLower t (C+10*(k:ℝ)) X k A))

theorem endpoint_of_model {ι : Type*} [Fintype ι] {t : ℝ} (m : EndpointModel ι t) : T12Endpoint t := by
  obtain ⟨c,hc,Ce,hCe,he⟩ := l23_energy m
  obtain ⟨Cc,D,hCc,hD,hc'⟩ := endpoint_counts m
  let C := max Ce Cc
  refine ⟨m.bsum,m.bdiff,c,C,D,m.bsum_pos,m.bdiff_pos,hc,hCe.trans_le (le_max_left _ _),hD,?_,?_⟩
  · filter_upwards [hc',eventually_ge_atTop (1:ℕ)] with X h hX
    have hpow := Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX) (le_max_right Ce Cc)
    constructor
    · exact h.1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · exact ⟨h.2.1.trans (mul_le_mul_of_nonneg_left hpow (by positivity)),
        h.2.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))⟩
  · filter_upwards [he,eventually_ge_atTop (1:ℕ)] with X h hX
    intro k hk hg A hA
    have hmono (u : ℝ) : energyLower t (Ce+u) X k A → energyLower t (C+u) X k A := fun h ↦ by
      unfold energyLower at h ⊢
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX) ?_) (by positivity)).trans h
      linarith [le_max_left Ce Cc]
    obtain ⟨h₁,h₂,h₃⟩ := h k hk hg A hA
    exact ⟨fun hu ↦ hmono _ (h₁ hu),fun hu ↦ hmono _ (h₂ hu),fun hu ↦ hmono _ (h₃ hu)⟩

/-- The finite signature and mass enclosures consumed by the algebraic certificate. -/
structure T12TypeMassInputs (sig : Type*) [Fintype sig] where
  prime : sig → Prop
  scores : ℕ → sig → ℤ
  mass : sig → ℝ
  H : ℕ
  J : ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  last_left_le : ∀ x, T12.residualCode prime 10000000 scores 7 x ≤ H
  last_right_le : ∀ x, T12.residualCode prime 10000000 scores 6 x ≤ J
  initial_mean : (T12.archivedOutwardMean:ℝ) ≤ T12.pairMean mass
    (T12.uncorrectedKernel (T12.primeIndicator prime) (fun j x ↦ (scores j x:ℝ)/10000000))
  terminal_mean : T12.pairMean mass (T12.terminalCharge (T12.residualCode prime 10000000 scores 7)
    (T12.residualCode prime 10000000 scores 6) a b H J 10000000) ≤ (T12.archivedTerminalCharge:ℝ)

/-- The outstanding analytic translation from the type comparison to physical slots.
Its output contains the centered model gap and the free-term spectral bounds, before
any endpoint energy or counting conclusion. -/
structure T12PhysicalInputs (sig ι : Type*) [Fintype sig] [Fintype ι] (v : T12TypeMassInputs sig) where
  assemble : DirichletGRHInput → SpectralInputs → DrollModelInputs →
    (∀ x y, ¬ (v.prime x ∧ v.prime y) → T12.comparisonKernel v.prime 10000000 v.scores v.a v.b v.H v.J x y ≤ 0) →
    ((T12.certifiedMargin:ℝ) < T12.pairMean v.mass
      (T12.comparisonKernel v.prime 10000000 v.scores v.a v.b v.H v.J) - (T12.archivedHaloAllowance:ℝ)) →
    EndpointModel ι (3087/25000)

theorem t12_endpoint {sig ι : Type*} [Fintype sig] [Fintype ι] (v : T12TypeMassInputs sig)
    (grh : DirichletGRHInput) (spectral : SpectralInputs) (droll : DrollModelInputs)
    (physical : T12PhysicalInputs sig ι v) : T12Endpoint (3087/25000) := by
  have hsign (x y : sig) (h : ¬ (v.prime x ∧ v.prime y)) := T12.comparisonKernel_nonprime_nonpos
    v.prime 10000000 (by decide) v.scores v.a v.b (v.last_left_le x) (v.last_right_le y) h
  have hmean := T12.comparisonKernel_positive_mean_of_archived_bounds v.mass v.prime 10000000 v.scores
    v.a v.b v.H v.J v.initial_mean v.terminal_mean
  exact endpoint_of_model (physical.assemble grh spectral droll hsign hmean)

/-- The physical model for the comparison with the dyadically rounded charge. -/
structure T12ArchivePhysicalInputs (sig ι : Type*) [Fintype sig] [Fintype ι]
    (mass : sig → ℝ) (prime : sig → Prop) (scores : ℕ → sig → ℤ) where
  assemble : DirichletGRHInput → SpectralInputs → DrollModelInputs →
    (∀ x y, ¬ (prime x ∧ prime y) → T12.archiveKernel prime scores x y ≤ 0) →
    ((T12.certifiedMargin:ℝ) < T12.pairMean mass (T12.archiveKernel prime scores) - (T12.archivedHaloAllowance:ℝ)) →
    EndpointModel ι (3087/25000)

theorem t12_endpoint_of_archive_intervals {sig ι : Type*} [Fintype sig] [Fintype ι]
    {mass : sig → ℝ} {prime : sig → Prop} {scores : ℕ → sig → ℤ}
    (v : T12.ArchiveIntervalInputs mass prime scores) (grh : DirichletGRHInput)
    (spectral : SpectralInputs) (droll : DrollModelInputs)
    (physical : T12ArchivePhysicalInputs sig ι mass prime scores) : T12Endpoint (3087/25000) := by
  have hmargin : (T12.certifiedMargin:ℝ) ≤ (7/100000:ℝ) := by norm_num [T12.certifiedMargin]
  exact endpoint_of_model (physical.assemble grh spectral droll
    (fun _ _ h ↦ T12.archiveKernel_nonprime_nonpos prime scores h) (hmargin.trans_lt v.positive_mean))

#print axioms l23_energy
#print axioms l17_fixedEnergy
#print axioms endpoint_counts
#print axioms t12_endpoint
#print axioms t12_endpoint_of_archive_intervals

end
end GoldbachT12.Endpoint
