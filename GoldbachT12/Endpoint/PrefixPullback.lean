import GoldbachT12.Endpoint.FareyTransfer
import GoldbachT12.Endpoint.PrefixTransfer
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Data.Rat.Cast.CharZero

/-! Pulling back a low-height rational approximation through the prefix map. -/

open Filter MeasureTheory

namespace GoldbachT12.Endpoint

theorem quotient_height_pullback {X Y m : ℕ} (hm : 0 < m) (hXY : X ≤ m*Y)
    (narrow : NarrowFareyChart X) (wide : WideFareyChart Y) (α : Torus) {M : ℝ}
    (hM : wide.toFareyChart.height (m • α) ≤ M) (hsmall : 2*((m:ℝ)*M) < Nat.sqrt X) :
    narrow.toFareyChart.height α ≤ (m:ℝ)*M := by
  let b := wide.numerator (m • α)
  let d := wide.denominator (m • α)
  let γ := wide.offset (m • α)
  have hd : 0 < d := wide.denominator_pos (m • α)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective α
  change (t:Torus) = α at ht
  have heq : (((m:ℝ)*t-((b:ℝ)/d+γ):ℝ):Torus) = 0 := by
    rw [AddCircle.coe_sub,← nsmul_eq_mul,AddCircle.coe_nsmul,ht,wide.represents,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp heq
  simp only [zsmul_eq_mul,mul_one] at hk
  let r : ℚ := Rat.divInt (b+k*(d:ℤ)) (↑(m*d):ℤ)
  have hrep : (((r.num:ℝ)/r.den+γ/m:ℝ):Torus) = α := by
    rw [← Rat.cast_def, ← ht]
    congr 1
    dsimp only [r]
    rw [Rat.cast_divInt]
    push_cast
    have hh := congrArg (fun z : ℝ ↦ z*(d:ℝ)) hk
    field_simp [hd'.ne'] at hh
    field_simp [hd'.ne',hm'.ne']
    nlinarith only [hh]
  have hden : r.den ≤ m*d := by
    dsimp only [r]
    rw [Rat.den_divInt,if_neg (by exact_mod_cast (Nat.mul_pos hm hd).ne'),Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  have hheight : (r.den:ℝ)*(1+(X:ℝ)*|γ/(m:ℝ)|) ≤ (m:ℝ)*M := by
    have hden' : (r.den:ℝ) ≤ (m:ℝ)*d := by exact_mod_cast hden
    have hXY' : (X:ℝ) ≤ (m:ℝ)*Y := by exact_mod_cast hXY
    rw [abs_div,abs_of_pos hm']
    calc
      _ ≤ (m:ℝ)*(d:ℝ)*(1+(X:ℝ)*(|γ| /(m:ℝ))) := by gcongr
      _ = (m:ℝ)*d+(X:ℝ)*d*|γ| := by field_simp
      _ ≤ (m:ℝ)*(d:ℝ)*(1+(Y:ℝ)*|γ|) := by
        nlinarith only [mul_le_mul_of_nonneg_right hXY' (show 0 ≤ (d:ℝ)*|γ| by positivity)]
      _ ≤ (m:ℝ)*M := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hM hm'.le
  rw [farey_low_height_eq narrow α r.den_pos r.reduced hrep hheight hsmall]
  exact hheight

theorem quotient_upperHeight {X Y m : ℕ} (hm : 0 < m) (hXY : X ≤ m*Y)
    (narrow : NarrowFareyChart X) (wide : WideFareyChart Y) (α : Torus) {M N : ℝ}
    (hsmall : 2*((m:ℝ)*M) < Nat.sqrt X) (hMN : (m:ℝ)*M < N)
    (hN : N ≤ narrow.toFareyChart.height α) : M < wide.toFareyChart.height (m • α) := by
  by_contra! hM
  exact not_le_of_gt hMN (hN.trans (quotient_height_pullback hm hXY narrow wide α hM hsmall))

theorem measurePreserving_prefix {m : ℕ} (hm : 0 < m) :
    MeasurePreserving (fun α : Torus ↦ m • α) haar haar := by
  let f : Torus →+ Torus := ⟨⟨fun α ↦ m • α,nsmul_zero _⟩,fun α β ↦ nsmul_add α β m⟩
  have hf : Continuous f := continuous_const_smul m
  have hs : Function.Surjective f := by
    intro α
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective α
    change (t:Torus) = α at ht
    refine ⟨((t/(m:ℝ):ℝ):Torus),?_⟩
    change m • ((t/(m:ℝ):ℝ):Torus) = α
    have hcancel : (m:ℝ)*(t/(m:ℝ)) = t := by
      field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne']
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hcancel,ht]
  have : Measure.IsAddHaarMeasure (Measure.map f haar) := Measure.isAddHaarMeasure_map_of_isFiniteMeasure haar f hf hs
  have : IsProbabilityMeasure (Measure.map f haar) := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  exact ⟨hf.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (Measure.map f haar) haar⟩

theorem squareIntegral_prefix_preimage {m : ℕ} (hm : 0 < m) (V : Set Torus) (hV : MeasurableSet V)
    {F : Torus → ℂ} (hF : MemLp F 2 haar) :
    L15.squareIntegral ((fun α : Torus ↦ m • α) ⁻¹' V) (fun α ↦ F (m • α)) = L15.squareIntegral V F := by
  have h := measurePreserving_prefix hm
  have hmF := (hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).aestronglyMeasurable
  rw [← h.map_eq] at hmF
  unfold L15.squareIntegral
  rw [← setIntegral_map hV hmF h.measurable.aemeasurable,h.map_eq]

noncomputable def prefixResidues (p : ProbabilityWeight) (m : ℕ) (σ : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Ico 0 (m:ℤ)).filter (fun c ↦ σ/(4*(m:ℝ)) ≤ residueMass p m c)

private theorem prefixResidues_bounds (p : ProbabilityWeight) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (c : prefixResidues p m σ) : 0 ≤ (c:ℤ) ∧ (c:ℤ) < m ∧ 0 < residueMass p m c := by
  classical
  obtain ⟨hc,hmass⟩ := Finset.mem_filter.mp c.2
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  exact ⟨(Finset.mem_Ico.mp hc).1,(Finset.mem_Ico.mp hc).2,(div_pos hσ (by positivity)).trans_le hmass⟩

noncomputable def prefixProbability (p : ProbabilityWeight) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (c : prefixResidues p m σ) : ProbabilityWeight :=
  let h := prefixResidues_bounds p hm hσ c
  residueProbability p h.1 h.2.1 h.2.2

theorem prefixProbability_squareMass (p : ProbabilityWeight) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (c : prefixResidues p m σ) : (prefixProbability p hm hσ c).squareMass ≤ (4*(m:ℝ)/σ)^2*p.squareMass := by
  classical
  let h := prefixResidues_bounds p hm hσ c
  have hmass := (Finset.mem_filter.mp c.2).2
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < σ/(4*(m:ℝ)) := by positivity
  have hsq : (σ/(4*(m:ℝ)))^2 ≤ (residueMass p m c)^2 := pow_le_pow_left₀ hpos.le hmass _
  have hp : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (residueProbability_squareMass p h.1 h.2.1 h.2.2).trans
    ((div_le_div_of_nonneg_left hp (pow_pos hpos 2) hsq).trans_eq ?_)
  field_simp

theorem prefixProbability_span (p : ProbabilityWeight) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (c : prefixResidues p m σ) {D : ℝ} (hspan : p.HasSpanAtMost D) :
    (prefixProbability p hm hσ c).HasSpanAtMost (D/(m:ℝ)+1) := by
  let h := prefixResidues_bounds p hm hσ c
  unfold prefixProbability
  simpa only [Int.cast_natCast] using residueProbability_span p h.1 h.2.1 h.2.2 hspan

theorem quotientSpectrum_integral_le {X Y m : ℕ} (hm : 0 < m) (hXY : X ≤ m*Y)
    (narrow : NarrowFareyChart X) (wide : WideFareyChart Y) (p : ProbabilityWeight)
    {σ ρ ρ' D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (hsmall : 2*((m:ℝ)*(Y:ℝ)^ρ') < Nat.sqrt X) (hcut : (m:ℝ)*(Y:ℝ)^ρ' < (X:ℝ)^ρ)
    {F : Torus → ℂ} (hF : MemLp F 2 haar)
    (hquot : ∀ c : prefixResidues p m σ,
      L15.squareIntegral (S' (prefixProbability p hm hσ c) (σ/2) ρ' wide.toFareyChart) F ≤ D) :
    L15.squareIntegral (S' p σ ρ narrow.toFareyChart) (fun α ↦ F (m • α)) ≤ (m:ℝ)*D := by
  classical
  let B (c : prefixResidues p m σ) := S' (prefixProbability p hm hσ c) (σ/2) ρ' wide.toFareyChart
  let A (c : prefixResidues p m σ) : Set Torus := (fun α : Torus ↦ m • α) ⁻¹' B c
  have hB (c : prefixResidues p m σ) : MeasurableSet (B c) := L15.measurableSet_upper_spectrum ..
  have hmp := measurePreserving_prefix hm
  have hF' := (hF.comp_measurePreserving hmp).integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hcover (α : Torus) (hα : α ∈ S' p σ ρ narrow.toFareyChart) : ∃ c, α ∈ A c := by
    have hmZ : (0:ℤ) < m := by exact_mod_cast hm
    obtain ⟨c,hc,hcMass,hcFourier⟩ := l11_residue_spectrum p hmZ hσ hα.1
    have hc' : c ∈ prefixResidues p m σ := Finset.mem_filter.mpr ⟨hc,by exact_mod_cast hcMass⟩
    let c' : prefixResidues p m σ := ⟨c,hc'⟩
    let h := prefixResidues_bounds p hm hσ c'
    have heq := residueProbability_fourier p h.1 h.2.1 h.2.2 α
    rw [heq,norm_mul,norm_mul,norm_phase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.2.2,mul_one] at hcFourier
    rw [mul_comm (σ/2)] at hcFourier
    refine ⟨c',?_,?_⟩
    · change σ/2 ≤ ‖(residueProbability p h.1 h.2.1 h.2.2).fourier (m • α)‖
      simpa only [natCast_zsmul] using le_of_mul_le_mul_left hcFourier h.2.2
    · exact (quotient_upperHeight hm hXY narrow wide α hsmall hcut hα.2).le
  have hU := L15.measurableSet_upper_spectrum p σ ρ narrow.toFareyChart
  have hbound := L15.integral_finset_cover_le hU hF' (fun _ ↦ sq_nonneg _) Finset.univ A
    (fun c _ ↦ hmp.measurable (hB c)) (fun α hα ↦ by
      obtain ⟨c,hc⟩ := hcover α hα
      exact ⟨c,Finset.mem_univ _,hc⟩)
  refine hbound.trans ?_
  calc
    _ ≤ ∑ _c : prefixResidues p m σ, D := Finset.sum_le_sum fun c _ ↦ by
      change L15.squareIntegral (A c) (fun α ↦ F (m • α)) ≤ D
      rw [squareIntegral_prefix_preimage hm (B c) (hB c) hF]
      exact hquot c
    _ = (Fintype.card (prefixResidues p m σ):ℝ)*D := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      rw [Fintype.card_coe]
      have h := Finset.card_filter_le (s := Finset.Ico (0:ℤ) (m:ℤ)) (fun c ↦ σ/(4*(m:ℝ)) ≤ residueMass p m c)
      simp only [Int.card_Ico,sub_zero,Int.toNat_natCast] at h
      exact Nat.cast_le.mpr (show (prefixResidues p m σ).card ≤ m from h)

theorem l11_l20_prefixSet_to_narrowProbability {a₀ a₁ C s δ : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2)
    (ha : a₀+2*s < a₁) (hδ : s < δ) : ∀ᶠ Y : ℕ in atTop,
      ∀ {X m : ℕ}, 0 < m → X ≤ m*Y → ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart Y)
        (p : ProbabilityWeight) (σ ρ ρ' S₀ : ℝ),
        p.HasSpanAtMost S₀ → S₀/(m:ℝ)+1 ≤ (Y:ℝ)*logScale Y^C →
        (4*(m:ℝ)/σ)^2*p.squareMass ≤ (Y:ℝ)^(-a₁) →
        0 < σ → (σ/2)⁻¹ ≤ (Y:ℝ)^s*logScale Y^C → σ ≤ 1 →
        2*((m:ℝ)*(Y:ℝ)^ρ') < Nat.sqrt X → (m:ℝ)*(Y:ℝ)^ρ' < (X:ℝ)^ρ →
        ∀ (F : Torus → ℂ), MemLp F 2 haar → ∀ D : ℝ, 0 ≤ D →
        (∀ a : Finset ℤ, (Y:ℝ)^a₀ ≤ (a.card:ℝ) → (↑a : Set ℤ) ⊆ Set.Icc (Y:ℤ) (2*Y) →
          L15.squareIntegral ({α | (Y:ℝ)^ρ' ≤ wide.toFareyChart.height α} ∩ setSpectrum a (σ/4)) F
            ≤ D*(Y:ℝ)^(1-δ)) →
        L15.squareIntegral (S' p σ ρ narrow.toFareyChart) (fun α ↦ F (m • α)) ≤ (m:ℝ)*(D*(Y:ℝ)^(1-(δ-s)/2)) := by
  filter_upwards [l20_squareIntegralTransfer hC hs hs₂ ha hδ] with Y h
  intro X m hm hXY narrow wide p σ ρ ρ' S₀ hspan hspanY hmass hσ hσlo hσ1 hsmall hcut F hF D hD hset
  refine quotientSpectrum_integral_le hm hXY narrow wide p hσ (by positivity) hsmall hcut hF (fun c ↦ ?_)
  obtain ⟨v,hv⟩ := prefixProbability_span p hm hσ c hspan
  have hspan' : (prefixProbability p hm hσ c).HasSpanAtMost ((Y:ℝ)*logScale Y^C) :=
    ⟨v,fun n hn ↦ ((hv n hn).imp id (fun hx ↦ hx.trans hspanY))⟩
  have hm' := (prefixProbability_squareMass p hm hσ c).trans hmass
  let H : Set Torus := {α | (Y:ℝ)^ρ' ≤ wide.toFareyChart.height α}
  have he : σ/2/2 = σ/4 := by ring
  have hu := h (prefixProbability p hm hσ c) (σ/2) hspan' hm' (by positivity) hσlo (by linarith)
    H F hF D hD (fun a ha ha' ↦ by rw [he]; exact hset a ha ha')
  rw [Set.inter_comm] at hu
  exact hu

#print axioms quotient_height_pullback
#print axioms quotient_upperHeight
#print axioms measurePreserving_prefix
#print axioms squareIntegral_prefix_preimage
#print axioms prefixProbability_squareMass
#print axioms prefixProbability_span
#print axioms quotientSpectrum_integral_le
#print axioms l11_l20_prefixSet_to_narrowProbability

end GoldbachT12.Endpoint
