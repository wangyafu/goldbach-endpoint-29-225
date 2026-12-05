import GoldbachT12.L15.Fourier
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! L11 division into residue classes, preserving normalized weights and their spectra. -/

open scoped BigOperators

namespace GoldbachT12.Endpoint

noncomputable section

def residueFiber (p : ProbabilityWeight) (q c : ℤ) : Finset ℤ :=
  p.coeff.support.filter (fun n ↦ n % q = c)

def residueMass (p : ProbabilityWeight) (q c : ℤ) : ℝ :=
  ∑ n ∈ residueFiber p q c, p.coeff n

def residueTransform (p : ProbabilityWeight) (q c : ℤ) (α : Torus) : ℂ :=
  fourierSum (residueFiber p q c) p.coeff α

private theorem residue_mass_sum (p : ProbabilityWeight) {q : ℤ} (hq : 0 < q) :
    ∑ c ∈ Finset.Ico 0 q, residueMass p q c = 1 := by
  rw [← p.mass_one]
  exact Finset.sum_fiberwise_of_maps_to (fun n _ ↦ Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg n hq.ne', Int.emod_lt_of_pos n hq⟩) _

private theorem residue_fourier_sum (p : ProbabilityWeight) {q : ℤ} (hq : 0 < q) (α : Torus) :
    ∑ c ∈ Finset.Ico 0 q, residueTransform p q c α = p.fourier α :=
  Finset.sum_fiberwise_of_maps_to (fun n _ ↦ Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg n hq.ne', Int.emod_lt_of_pos n hq⟩) _

private theorem norm_residueTransform_le (p : ProbabilityWeight) (q c : ℤ) (α : Torus) :
    ‖residueTransform p q c α‖ ≤ residueMass p q c := by
  unfold residueTransform fourierSum residueMass
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg n)])

theorem l11_residue_spectrum (p : ProbabilityWeight) {q : ℤ} (hq : 0 < q) {σ : ℝ} (hσ : 0 < σ)
    {α : Torus} (h : α ∈ S p σ) :
    ∃ c ∈ Finset.Ico 0 q, σ/(4*(q:ℝ)) ≤ residueMass p q c ∧
      (σ/2)*residueMass p q c ≤ ‖residueTransform p q c α‖ := by
  classical
  let R := Finset.Ico (0:ℤ) q
  let small := R.filter (fun c ↦ residueMass p q c < σ/(4*(q:ℝ)))
  let large := R.filter (fun c ↦ ¬residueMass p q c < σ/(4*(q:ℝ)))
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hcard : (R.card:ℝ) = q := by
    have hc : R.card = q.toNat := by simp [R, Int.card_Ico]
    rw [hc, ← Int.cast_natCast, Int.toNat_of_nonneg hq.le]
  have hsmall : ∑ c ∈ small, ‖residueTransform p q c α‖ ≤ σ/4 := by
    calc
      _ ≤ ∑ _c ∈ small, σ/(4*(q:ℝ)) := Finset.sum_le_sum fun c hc ↦
        (norm_residueTransform_le p q c α).trans (Finset.mem_filter.mp hc).2.le
      _ ≤ ∑ _c ∈ R, σ/(4*(q:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  by_contra! hn
  have hlarge : ∑ c ∈ large, ‖residueTransform p q c α‖ ≤ σ/2 := by
    calc
      _ ≤ ∑ c ∈ large, (σ/2)*residueMass p q c := Finset.sum_le_sum fun c hc ↦ by
        obtain ⟨hc,hm⟩ := Finset.mem_filter.mp hc
        exact (hn c hc (le_of_not_gt hm)).le
      _ ≤ ∑ c ∈ R, (σ/2)*residueMass p q c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun c _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ p.nonneg n))
      _ = _ := by rw [← Finset.mul_sum, residue_mass_sum p hq, mul_one]
  have hsum := Finset.sum_filter_add_sum_filter_not R (fun c ↦ residueMass p q c < σ/(4*(q:ℝ)))
    (fun c ↦ ‖residueTransform p q c α‖)
  have htriangle := norm_sum_le R (fun c ↦ residueTransform p q c α)
  change σ ≤ ‖p.fourier α‖ at h
  rw [residue_fourier_sum p hq, ← hsum] at htriangle
  linarith only [h, htriangle,hlarge,hsmall,hσ]

def quotientSupport (p : ProbabilityWeight) (q c : ℤ) : Finset ℤ :=
  (residueFiber p q c).image (fun n ↦ n / q)

private theorem quotient_weight_sum {M : Type*} [AddCommMonoid M] (p : ProbabilityWeight)
    (q c : ℤ) (f : ℤ → M) :
    ∑ k ∈ quotientSupport p q c, f (c+q*k) = ∑ n ∈ residueFiber p q c, f n := by
  rw [quotientSupport, Finset.sum_image]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h := (Finset.mem_filter.mp hn).2
    rw [← h, Int.emod_add_mul_ediv]
  · intro n hn m hm he
    change n/q = m/q at he
    have hn' := (Finset.mem_filter.mp hn).2
    have hm' := (Finset.mem_filter.mp hm).2
    rw [← Int.emod_add_mul_ediv n q, ← Int.emod_add_mul_ediv m q, hn', hm', he]

private theorem quotientCoeff_mem (p : ProbabilityWeight) (q c k : ℤ)
    (h : p.coeff (c+q*k) ≠ 0) (hc : 0 ≤ c) (hcq : c < q) : k ∈ quotientSupport p q c := by
  have hq : q ≠ 0 := by omega
  refine Finset.mem_image.mpr ⟨c+q*k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,?_⟩,?_⟩
  · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc hcq]
  · rw [Int.add_mul_ediv_left c k hq, Int.ediv_eq_zero_of_lt hc hcq, zero_add]

private def normalizedResidueCoeff (p : ProbabilityWeight) {q c : ℤ} (hc : 0 ≤ c) (hcq : c < q) :
    ℤ →₀ ℝ :=
  Finsupp.onFinset (quotientSupport p q c)
    (fun k ↦ p.coeff (c+q*k)/(residueMass p q c))
    (fun k hk ↦ quotientCoeff_mem p q c k (fun h ↦ hk (by simp [h])) hc hcq)

private theorem normalizedResidueCoeff_support (p : ProbabilityWeight) {q c : ℤ}
    (hc : 0 ≤ c) (hcq : c < q) (hm : 0 < residueMass p q c) :
    (normalizedResidueCoeff p hc hcq).support = quotientSupport p q c := by
  ext k
  rw [Finsupp.mem_support_iff]
  change p.coeff (c+q*k)/residueMass p q c ≠ 0 ↔ _
  rw [div_ne_zero_iff]
  refine ⟨fun h ↦ quotientCoeff_mem p q c k h.1 hc hcq,fun hk ↦ ⟨?_,hm.ne'⟩⟩
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
  rw [← he, Int.emod_add_mul_ediv]
  exact Finsupp.mem_support_iff.mp hn

def residueProbability (p : ProbabilityWeight) {q c : ℤ} (hc : 0 ≤ c) (hcq : c < q)
    (hm : 0 < residueMass p q c) : ProbabilityWeight where
  coeff := normalizedResidueCoeff p hc hcq
  nonneg := fun k ↦ div_nonneg (p.nonneg _) hm.le
  mass_one := by
    rw [normalizedResidueCoeff_support p hc hcq hm]
    change (∑ k ∈ quotientSupport p q c, p.coeff (c+q*k)/residueMass p q c) = 1
    rw [← Finset.sum_div, quotient_weight_sum, ← residueMass, div_self hm.ne']

theorem residueProbability_squareMass (p : ProbabilityWeight) {q c : ℤ} (hc : 0 ≤ c) (hcq : c < q)
    (hm : 0 < residueMass p q c) : (residueProbability p hc hcq hm).squareMass ≤
      p.squareMass / (residueMass p q c)^2 := by
  unfold ProbabilityWeight.squareMass
  rw [show (residueProbability p hc hcq hm).coeff = normalizedResidueCoeff p hc hcq from rfl,
    normalizedResidueCoeff_support p hc hcq hm]
  change (∑ k ∈ quotientSupport p q c, (p.coeff (c+q*k)/residueMass p q c)^2) ≤ _
  simp_rw [div_pow]
  rw [← Finset.sum_div, quotient_weight_sum p q c (fun n ↦ (p.coeff n)^2)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)) (sq_nonneg _)

theorem residueProbability_fourier (p : ProbabilityWeight) {q c : ℤ} (hc : 0 ≤ c) (hcq : c < q)
    (hm : 0 < residueMass p q c) (α : Torus) :
    residueTransform p q c α = (residueMass p q c:ℂ)*phase c α*
      (residueProbability p hc hcq hm).fourier (q • α) := by
  unfold residueTransform ProbabilityWeight.fourier fourierSum
  rw [show (residueProbability p hc hcq hm).coeff = normalizedResidueCoeff p hc hcq from rfl,
    normalizedResidueCoeff_support p hc hcq hm, Finset.mul_sum]
  rw [← quotient_weight_sum p q c (fun n ↦ (p.coeff n:ℂ)*phase n α)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (p.coeff (c+q*k):ℂ)*phase (c+q*k) α = _ *
    (((p.coeff (c+q*k)/residueMass p q c:ℝ):ℂ)*phase k (q • α))
  rw [phase_add, mul_comm q k, L15.phase_mul, Complex.ofReal_div]
  have hm' : (residueMass p q c:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem residueProbability_span (p : ProbabilityWeight) {q c : ℤ} (hc : 0 ≤ c) (hcq : c < q)
    (hm : 0 < residueMass p q c) {D : ℝ} (hspan : p.HasSpanAtMost D) :
    (residueProbability p hc hcq hm).HasSpanAtMost (D/(q:ℝ)+1) := by
  obtain ⟨m,hmspan⟩ := hspan
  refine ⟨m/q,fun k hk ↦ ?_⟩
  change k ∈ (normalizedResidueCoeff p hc hcq).support at hk
  rw [normalizedResidueCoeff_support p hc hcq hm] at hk
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hn,hmod⟩ := Finset.mem_filter.mp hn
  obtain ⟨hle,hd⟩ := hmspan n hn
  have hq : 0 < q := hc.trans_lt hcq
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨Int.ediv_le_ediv hq hle,?_⟩
  have he : ((q*(n/q-m/q):ℤ):ℝ) = ((n-m:ℤ):ℝ) + (m%q:ℤ) - (c:ℝ) := by
    push_cast
    exact_mod_cast (show q*(n/q-m/q) = n-m+m%q-c by
      rw [mul_sub]
      linarith [Int.emod_add_mul_ediv n q,Int.emod_add_mul_ediv m q])
  have hh : ((m%q:ℤ):ℝ) ≤ q := by exact_mod_cast (Int.emod_lt_of_pos m hq).le
  have hc' : (0:ℝ) ≤ c := by exact_mod_cast hc
  have hdq : (q:ℝ)*(D/(q:ℝ)+1) = D+q := by field_simp
  have hmul : (q:ℝ)*((n/q-m/q:ℤ):ℝ) ≤ (q:ℝ)*(D/(q:ℝ)+1) := by
    rw [← Int.cast_mul, he, hdq]
    linarith only [hd,hh,hc']
  exact le_of_mul_le_mul_left hmul hq'

theorem l11_quotient_spectrum (p : ProbabilityWeight) {q : ℤ} (hq : 0 < q) {σ : ℝ} (hσ : 0 < σ)
    {α : Torus} (h : α ∈ S p σ) : ∃ (c : ℤ) (hc : 0 ≤ c) (hcq : c < q) (hm : 0 < residueMass p q c),
      q • α ∈ S (residueProbability p hc hcq hm) (σ/2) ∧
      (residueProbability p hc hcq hm).squareMass ≤ (4*(q:ℝ)/σ)^2*p.squareMass := by
  obtain ⟨c,hc,hm,hcLarge⟩ := l11_residue_spectrum p hq hσ h
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hc
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm0 := (div_pos hσ (show 0 < 4*(q:ℝ) by positivity)).trans_le hm
  refine ⟨c,h₁,h₂,hm0,?_,?_⟩
  · rw [residueProbability_fourier p h₁ h₂ hm0 α, norm_mul, norm_mul, norm_phase,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, mul_one] at hcLarge
    rw [mul_comm (σ/2)] at hcLarge
    exact le_of_mul_le_mul_left hcLarge hm0
  · refine (residueProbability_squareMass p h₁ h₂ hm0).trans ?_
    have hpos : 0 < σ/(4*(q:ℝ)) := by positivity
    have hsq : (σ/(4*(q:ℝ)))^2 ≤ (residueMass p q c)^2 := pow_le_pow_left₀ hpos.le hm _
    have hpm : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (div_le_div_of_nonneg_left hpm (pow_pos hpos 2) hsq).trans_eq ?_
    field_simp

#print axioms l11_residue_spectrum
#print axioms residueProbability
#print axioms residueProbability_squareMass
#print axioms residueProbability_fourier
#print axioms residueProbability_span
#print axioms l11_quotient_spectrum

end
end GoldbachT12.Endpoint
