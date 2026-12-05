import GoldbachT12.L15.FareyEnvelope
import GoldbachT12.Endpoint.SpectrumTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.GCD

/-! At sufficiently low wide height, the two Farey charts select the same reduced fraction. -/

open Filter MeasureTheory

namespace GoldbachT12.Endpoint

theorem reduced_farey_eq_of_close {a b : ℤ} {q d : ℕ} {β γ : ℝ}
    (hq : 0 < q) (hd : 0 < d) (hrq : Nat.Coprime a.natAbs q) (hrd : Nat.Coprime b.natAbs d)
    (hre : (((a:ℝ)/q+β:ℝ):Torus) = (((b:ℝ)/d+γ:ℝ):Torus))
    (hclose : (q:ℝ)*(d:ℝ)*(|γ| + |β|) < 1) : q = d ∧ β = γ := by
  have hq : (0:ℝ) < q := by exact_mod_cast hq
  have hd : (0:ℝ) < d := by exact_mod_cast hd
  have heq : ((((a:ℝ)/q+β)-((b:ℝ)/d+γ):ℝ):Torus) = 0 := by
    rw [AddCircle.coe_sub, hre, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp heq
  simp only [zsmul_eq_mul, mul_one] at hk
  let z := a*(d:ℤ)-b*(q:ℤ)-k*(q:ℤ)*(d:ℤ)
  have hz : (z:ℝ) = (q:ℝ)*(d:ℝ)*(γ-β) := by
    have hh := congrArg (fun t : ℝ ↦ t*((q:ℝ)*(d:ℝ))) hk
    field_simp [hq.ne',hd.ne'] at hh
    dsimp only [z]
    push_cast
    nlinarith only [hh]
  have hzlt : |(z:ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos (mul_pos hq hd)]
    calc
      _ ≤ (q:ℝ)*(d:ℝ)*(|γ| + |β|) :=
        mul_le_mul_of_nonneg_left (by simpa [sub_eq_add_neg] using abs_add_le γ (-β)) (by positivity)
      _ < 1 := hclose
  obtain ⟨hl,hu⟩ := abs_lt.mp hzlt
  have hl' : (-1:ℤ) < z := by exact_mod_cast hl
  have hu' : z < (1:ℤ) := by exact_mod_cast hu
  have hzero : z = 0 := by omega
  have hoff : γ = β := by
    rw [hzero,Int.cast_zero, eq_comm] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_pos hq hd).ne')
  have hdvdq : (q:ℤ) ∣ a*(d:ℤ) := by
    refine ⟨b+k*d,?_⟩
    dsimp only [z] at hzero
    linear_combination hzero
  have hdvdd : (d:ℤ) ∣ b*(q:ℤ) := by
    refine ⟨a-k*q,?_⟩
    dsimp only [z] at hzero
    linear_combination -hzero
  have hcopq : Int.gcd (q:ℤ) a = 1 := by
    exact hrq.symm
  have hcopd : Int.gcd (d:ℤ) b = 1 := by
    exact hrd.symm
  have hq_dvd_d : q ∣ d := by exact_mod_cast Int.dvd_of_dvd_mul_right_of_gcd_one hdvdq hcopq
  have hd_dvd_q : d ∣ q := by exact_mod_cast Int.dvd_of_dvd_mul_right_of_gcd_one hdvdd hcopd
  have hqd : q = d := Nat.dvd_antisymm hq_dvd_d hd_dvd_q
  exact ⟨hqd,hoff.symm⟩

theorem farey_low_height_eq {X : ℕ} (narrow : NarrowFareyChart X) (α : Torus)
    {b : ℤ} {d : ℕ} {γ M : ℝ} (hd0 : 0 < d) (hrd : Nat.Coprime b.natAbs d)
    (hrep : (((b:ℝ)/d+γ:ℝ):Torus) = α)
    (hM : (d:ℝ)*(1+(X:ℝ)*|γ|) ≤ M) (hsmall : 2*M < Nat.sqrt X) :
    narrow.toFareyChart.height α = (d:ℝ)*(1+(X:ℝ)*|γ|) := by
  let a := narrow.numerator α
  let q := narrow.denominator α
  let β := narrow.offset α
  let Q : ℝ := Nat.sqrt X
  have hq : (0:ℝ) < q := by exact_mod_cast narrow.denominator_pos α
  have hd : (0:ℝ) < d := by exact_mod_cast hd0
  have hqQ : (q:ℝ) ≤ Q := by dsimp only [q,Q]; exact_mod_cast narrow.denominator_le α
  have hQ : 0 < Q := hq.trans_le hqQ
  have hQX : Q^2 ≤ (X:ℝ) := by dsimp only [Q]; exact_mod_cast Nat.sqrt_le' X
  have hdM : (d:ℝ) ≤ M := (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (by positivity))).trans hM
  have hβ := (le_div_iff₀ (show 0 < (q:ℝ)*(Q+1) by positivity)).mp (narrow.offset_le α)
  change |β| *((q:ℝ)*(Q+1)) ≤ 1 at hβ
  have hbQ : (q:ℝ)*(d:ℝ)*|β| ≤ M/Q := by
    apply (le_div_iff₀ hQ).mpr
    calc
      _ = (|β| *((q:ℝ)*Q))*(d:ℝ) := by ring
      _ ≤ (|β| *((q:ℝ)*(Q+1)))*(d:ℝ) := by gcongr; linarith
      _ ≤ M := by nlinarith only [mul_le_mul_of_nonneg_right hβ hd.le,hdM]
  have hgQ : (q:ℝ)*(d:ℝ)*|γ| ≤ M/Q := by
    apply (le_div_iff₀ hQ).mpr
    calc
      _ = ((q:ℝ)*Q)*((d:ℝ)*|γ|) := by ring
      _ ≤ (X:ℝ)*((d:ℝ)*|γ|) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [sq] at hQX
        exact (mul_le_mul_of_nonneg_right hqQ hQ.le).trans hQX
      _ ≤ M := by nlinarith only [hM, hd]
  have hre : (((a:ℝ)/q+β:ℝ):Torus) = (((b:ℝ)/d+γ:ℝ):Torus) :=
    (narrow.represents α).trans hrep.symm
  have hclose : (q:ℝ)*(d:ℝ)*(|γ| + |β|) < 1 := by
    have hdM : 2*M/Q < 1 := (div_lt_one hQ).mpr hsmall
    nlinarith only [hbQ,hgQ,hdM,show M/Q+M/Q = 2*M/Q by ring]
  obtain ⟨hqd,hoff⟩ := reduced_farey_eq_of_close (narrow.denominator_pos α) hd0
    (narrow.reduced α) hrd hre hclose
  change q = d at hqd
  change β = γ at hoff
  change (q:ℝ)*(1+(X:ℝ)*|β|) = (d:ℝ)*(1+(X:ℝ)*|γ|)
  rw [hqd,hoff]

theorem farey_lowWide_height_eq {X : ℕ} (narrow : NarrowFareyChart X) (wide : WideFareyChart X)
    (α : Torus) {M : ℝ} (hM : wide.toFareyChart.height α ≤ M) (hsmall : 2*M < Nat.sqrt X) :
    narrow.toFareyChart.height α = wide.toFareyChart.height α :=
  farey_low_height_eq narrow α (wide.denominator_pos α) (wide.reduced α) (wide.represents α) hM hsmall

theorem upperSpectrum_narrow_subset_wide : ∀ᶠ X : ℕ in atTop,
    ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart X) (p : ProbabilityWeight) (σ : ℝ),
      S' p σ (1/60) narrow.toFareyChart ⊆ S' p σ (1/120) wide.toFareyChart := by
  have hg : Tendsto (fun X : ℕ ↦ (X:ℝ)^(1/2-1/120:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_ge_atTop 4,eventually_ge_atTop (2:ℕ)] with X hg hX
  intro narrow wide p σ α hα
  refine ⟨hα.1,?_⟩
  change (X:ℝ)^(1/120:ℝ) ≤ wide.toFareyChart.height α
  by_contra! hw
  have hXr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX0 : (0:ℝ) < X := zero_lt_one.trans hXr
  have hM : 1 < (X:ℝ)^(1/120:ℝ) := Real.one_lt_rpow hXr (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hX0.le (1/120:ℝ))
  rw [← Real.rpow_add hX0,show (1/2-1/120:ℝ)+1/120 = 1/2 by ring, ← Real.sqrt_eq_rpow] at hh
  have hsmall : 2*(X:ℝ)^(1/120:ℝ) < Nat.sqrt X := by
    linarith only [hh,hM,(Real.real_sqrt_lt_nat_sqrt_succ (a := X))]
  have he := farey_lowWide_height_eq narrow wide α hw.le hsmall
  have hn := hα.2
  change (X:ℝ)^(1/60:ℝ) ≤ narrow.toFareyChart.height α at hn
  rw [he] at hn
  exact not_lt_of_ge ((Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num : (1/120:ℝ) ≤ 1/60)).trans hn) hw

theorem l20_wideSet_to_narrowProbability {a₀ a₁ C s δ : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2)
    (ha : a₀+2*s < a₁) (hδ : s < δ) : ∀ᶠ X : ℕ in atTop,
      ∀ (narrow : NarrowFareyChart X) (wide : WideFareyChart X) (p : ProbabilityWeight) (σ : ℝ),
        p.HasSpanAtMost ((X:ℝ)*logScale X^C) → p.squareMass ≤ (X:ℝ)^(-a₁) →
        0 < σ → σ⁻¹ ≤ (X:ℝ)^s*logScale X^C → σ ≤ 1 →
        ∀ (F : Torus → ℂ), MemLp F 2 haar → ∀ D : ℝ, 0 ≤ D →
        (∀ a : Finset ℤ, (X:ℝ)^a₀ ≤ (a.card:ℝ) → (↑a : Set ℤ) ⊆ Set.Icc (X:ℤ) (2*X) →
          L15.squareIntegral ({α | (X:ℝ)^(1/120:ℝ) ≤ wide.toFareyChart.height α} ∩ setSpectrum a (σ/2)) F
            ≤ D*(X:ℝ)^(1-δ)) →
        L15.squareIntegral (S' p σ (1/60) narrow.toFareyChart) F ≤ D*(X:ℝ)^(1-(δ-s)/2) := by
  filter_upwards [upperSpectrum_narrow_subset_wide,l20_squareIntegralTransfer hC hs hs₂ ha hδ] with X hc ht
  intro narrow wide p σ hspan hmass hσ hlow hu F hF D hD hset
  have hb := ht p σ hspan hmass hσ hlow hu {α | (X:ℝ)^(1/120:ℝ) ≤ wide.toFareyChart.height α} F hF D hD hset
  rw [Set.inter_comm] at hb
  exact (L15.squareIntegral_mono hF (hc narrow wide p σ)).trans hb

#print axioms reduced_farey_eq_of_close
#print axioms farey_low_height_eq
#print axioms farey_lowWide_height_eq
#print axioms upperSpectrum_narrow_subset_wide
#print axioms l20_wideSet_to_narrowProbability

end GoldbachT12.Endpoint
