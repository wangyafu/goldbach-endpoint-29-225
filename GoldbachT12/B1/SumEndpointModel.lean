import GoldbachT12.L17_L23_EndpointMain

/-! The sum-only deduction of the counting and growing-order energy bounds. -/

open Filter

namespace GoldbachT12.Endpoint

noncomputable section

structure SumEndpointModel (ι : Type*) [Fintype ι] (t : ℝ) where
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
  sumModels : ∀ᶠ X : ℕ in atTop, ∀ j : Fin 4,
    Nonempty (LocalComparison ι d slots X C K ρ t δ e A s r margin (sumQuarter X bsum j))

def SumEndpoint (t : ℝ) : Prop :=
  ∃ bsum c C D : ℝ, 0 < bsum ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ X : ℕ in atTop,
      ((fewSums X bsum).card : ℝ) ≤ (X:ℝ)^t * logScale X^C ∧
      ((classicalExceptions X).card : ℝ) ≤ D * (X:ℝ)^t * logScale X^C) ∧
    (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
      (A ⊆ fewSums X bsum → energyLower t (C + 11*(k:ℝ)) X k A) ∧
      (A ⊆ sumQuarter X bsum 0 → energyLower t (C + 10*(k:ℝ)) X k A))

theorem l23_sum_energy {ι : Type*} [Fintype ι] {t : ℝ} (m : SumEndpointModel ι t) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
        (A ⊆ fewSums X m.bsum → energyLower t (C+11*(k:ℝ)) X k A) ∧
        (A ⊆ sumQuarter X m.bsum 0 → energyLower t (C+10*(k:ℝ)) X k A) := by
  obtain ⟨c, hc, h⟩ := l23_localEnergy ι m.d m.slots m.slots_pos m.C_large m.long_budget
    m.K_large m.count_budget m.s_lt_t m.t_pos m.δ_pos m.envelope_low m.envelope_mass
    m.A_nonneg m.s_pos m.r_pos m.margin_pos
  let C := L15.rowThresholdExponent m.C + 1
  have hC : 0 < C := by unfold C L15.rowThresholdExponent; linarith [m.C_large]
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [h, m.sumModels, tendsto_logScale.eventually_ge_atTop 16] with X hAt hs hL
  intro k hk hg A hA
  have hlocal (j : Fin 4) (B : Finset ℤ) (hB : B ⊆ sumQuarter X m.bsum j) (hn : B.Nonempty) :
      (B.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C-10*(k:ℝ)) ≤ (additiveEnergy k B:ℝ) := by
    obtain ⟨D⟩ := hs j
    simpa only [C, neg_add, sub_eq_add_neg] using hAt _ D k hk hg B hB hn
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · simpa only [energyLower, neg_add, sub_eq_add_neg] using sum_energy_extend hL hsub hA hlocal
  · simpa only [energyLower, neg_add, sub_eq_add_neg] using hlocal 0 A hsub hA

theorem sum_endpoint_of_energy {b c C t : ℝ} (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (ht : 0 < t)
    (he : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
      (A ⊆ fewSums X b → energyLower t (C + 11*(k:ℝ)) X k A) ∧
      (A ⊆ sumQuarter X b 0 → energyLower t (C + 10*(k:ℝ)) X k A)) : SumEndpoint t := by
  let C₁ := C + 11
  have hcount : ∀ᶠ X : ℕ in atTop, ((fewSums X b).card : ℝ) ≤ (X:ℝ)^t * logScale X^C₁ := by
    filter_upwards [he, fixed_growthWindow hc 1 (by decide), eventually_ge_atTop (1:ℕ)] with X h hk hX
    refine local_count_of_energy _ hX _ _ fun hn ↦ ?_
    have henergy := (h 1 (by decide) hk (fewSums X b) hn).1 (fun _ hn ↦ hn)
    simpa only [energyLower, C₁, Nat.cast_one, mul_one] using henergy
  have hcDyadic : ∀ᶠ X : ℕ in atTop,
      ((fewSums X b).card : ℝ) ≤ (1:ℝ) * (X:ℝ)^t * logScale X^C₁ :=
    hcount.mono fun _ hx ↦ by simpa only [one_mul] using hx
  obtain ⟨D, hD, hclass⟩ := classicalExceptions_dyadic hb.le
    (show 0 ≤ C₁ by positivity) ht (by norm_num) hcDyadic
  refine ⟨b, c, C₁, D, hb, hc, by positivity, hD, hcount.and hclass, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1:ℕ)] with X h hX
  intro k hk hg A hA
  have hmono (u : ℝ) : energyLower t (C+u) X k A → energyLower t (C₁+u) X k A := fun h₀ ↦ by
    unfold energyLower at h₀ ⊢
    have hpow := Real.rpow_le_rpow_of_exponent_le (logScale_one_le hX)
      (show -(C₁+u) ≤ -(C+u) by dsimp [C₁]; linarith)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans h₀
  obtain ⟨h₁, h₂⟩ := h k hk hg A hA
  exact ⟨fun hs ↦ hmono _ (h₁ hs), fun hs ↦ hmono _ (h₂ hs)⟩

theorem sum_endpoint_of_model {ι : Type*} [Fintype ι] {t : ℝ}
    (m : SumEndpointModel ι t) : SumEndpoint t := by
  obtain ⟨c, hc, C, hC, he⟩ := l23_sum_energy m
  exact sum_endpoint_of_energy m.bsum_pos hc hC m.t_pos he

#print axioms l23_sum_energy
#print axioms sum_endpoint_of_energy
#print axioms sum_endpoint_of_model

end

end GoldbachT12.Endpoint
