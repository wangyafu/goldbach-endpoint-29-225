import GoldbachT12.Endpoint.BranchClosure
import GoldbachT12.Endpoint.Targets

/-! The endpoint deduction from the model discrepancy and the unstopped spectral estimate. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.Endpoint

open L15 L16 L22

noncomputable section

def roughCutoff (X : ℕ) (t : ℝ) : ℕ := ⌈(2*(X:ℝ))^t⌉₊

/-- The physical comparison after constructing the centered model. The two analytic
inputs here are the coefficient discrepancy and the bare spectral estimate on the free term. -/
structure LocalComparison (ι : Type*) [Fintype ι] (d b X : ℕ)
    (C K ρ t δ e A s r m₀ : ℝ) (target : Finset ℤ) where
  slot : ι → CenteredSlot d b X (roughCutoff X t) C K ρ t δ e A
  target_interval : (target : Set ℤ) ⊆ Set.Icc (X:ℤ) (2*X)
  gap : ∀ n ∈ target, coefficientGap Finset.univ (fun i ↦ (slot i).F)
    (fun i ↦ finiteTransform X ((slot i).branch.originalWeight (roughCutoff X t))) n ≤ -m₀*X
  wholeCircle : ∀ i, mixedIntegral Set.univ (slot i).F
    (finiteTransform X ((slot i).branch.originalWeight (roughCutoff X t))) ≤ K*X*logScale X^2
  freeSpectrum : ∀ (i : ι) (p : ProbabilityWeight) (σ z : ℝ),
    p.HasSpanAtMost ((X:ℝ)*logScale X^C) → 0 < σ → σ ≤ 1 → (σ^2)⁻¹ ≤ (X:ℝ)^s →
    p.squareMass ≤ (X:ℝ)^(-t) * logScale X^(-rowThresholdExponent C-1) * σ^2 →
    z = logScale X^(shortSideExponent C+1) * (σ^2)⁻¹ →
    squareIntegral (S' p σ ρ (slot i).chart.toFareyChart)
      (finiteTransform X (productFreePart (slot i).branch z ((X:ℝ)^r) (roughCutoff X t))) ≤
      K*X*logScale X^(-C-6)

private theorem cutoff_diagonal {X : ℕ} (hX : 1 ≤ X) {t C : ℝ} (ht : 0 < t)
    (hL : 4*((2:ℝ)^t+1) ≤ logScale X) :
    (X:ℝ)^(-t)*logScale X^(-rowThresholdExponent C-1) ≤
      (4*(roughCutoff X t:ℝ)*logScale X^rowThresholdExponent C)⁻¹ := by
  let L := logScale X
  let A := rowThresholdExponent C
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hXp := zero_lt_one.trans_le hXr
  have htX := Real.one_le_rpow hXr ht.le
  have hLp := zero_lt_one.trans_le (logScale_one_le hX)
  have hZ : (roughCutoff X t:ℝ) ≤ ((2:ℝ)^t+1)*(X:ℝ)^t := by
    calc
      _ ≤ (2*(X:ℝ))^t+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = (2:ℝ)^t*(X:ℝ)^t+1 := by rw [Real.mul_rpow (by norm_num) hXp.le]
      _ ≤ _ := by nlinarith only [htX]
  have hZp : 0 < (roughCutoff X t:ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans_le (Nat.le_ceil _)
  have hz : 4*(roughCutoff X t:ℝ) ≤ (X:ℝ)^t*L := by
    have hh := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hXp.le t)
    nlinarith only [hZ,hh]
  have hinv := (inv_le_inv₀ (show 0 < (X:ℝ)^t*L*L^A by positivity)
    (show 0 < 4*(roughCutoff X t:ℝ)*L^A by positivity)).mpr
    (mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hLp.le A))
  have he : (X:ℝ)^(-t)*L^(-A-1) = ((X:ℝ)^t*L*L^A)⁻¹ := by
    rw [Real.rpow_neg hXp.le, show -A-1 = -(A+1) by ring, Real.rpow_neg hLp.le,
      Real.rpow_add hLp, Real.rpow_one]
    simp only [mul_inv]
    ring
  exact he.le.trans hinv

theorem l23_localEnergy (ι : Type*) [Fintype ι] (d b : ℕ) (hb : 0 < b)
    {C K ρ t δ e A s r m₀ : ℝ}
    (hC : 2 ≤ C) (hCL : (2^(2*d)-1:ℕ)+3 ≤ 2*C) (hK : 1 ≤ K) (hKB : 9*(b:ℝ) ≤ K)
    (hst : s < t) (ht₀ : 0 < t) (hδ : 0 < δ) (hρ : 2*e+s < ρ) (ht : 2*e+s < t)
    (hA : 0 ≤ A) (hs : 0 < s) (hr : 0 < r) (hm₀ : 0 < m₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ (T : Finset ℤ)
      (_ : LocalComparison ι d b X C K ρ t δ e A s r m₀ T),
      ∀ (k : ℕ), 0 < k → growthWindow X c k → ∀ B : Finset ℤ, B ⊆ T → B.Nonempty →
        (B.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-rowThresholdExponent C-1-10*(k:ℝ)) ≤
          (additiveEnergy k B:ℝ) := by
  obtain ⟨c₀,hc₀,hdec⟩ := l23_slotDecomposition d b hb (ρ := ρ) (δ := δ) (e := e) hC hK ht₀ hr hA
  obtain ⟨c,hc,hparams⟩ := growth_parameters (D := shortSideExponent C+1) (by unfold shortSideExponent; linarith) hc₀ hs
  obtain ⟨B₀,hB₀,hmixed⟩ := l17_l23_mixed_of_freeSpectrum d b hC hCL hK hKB (A := A) hst hδ hρ ht
  refine ⟨c,hc,?_⟩
  let J : ℝ := Fintype.card ι
  let G : ℝ := J*(B₀+K)
  have hG : 0 ≤ G := by positivity
  filter_upwards [hdec,hparams,hmixed,eventually_ge_atTop (1:ℕ),
    tendsto_logScale.eventually_ge_atTop (4*((2:ℝ)^t+1)), tendsto_logScale.eventually_ge_atTop 2,
    tendsto_logScale.eventually_ge_atTop (2*G/m₀+1)] with X hdec hparams hmixed hX hLdiag hL2 hLG
  intro T data k hk hk' B hBT hB
  let L := logScale X
  let η := L^(-5:ℝ)
  let σ := η^k
  let z := L^(shortSideExponent C+1)*(σ^2)⁻¹
  let Z := roughCutoff X t
  let M := (X:ℝ)^(-t) * L^(-rowThresholdExponent C-1)*σ^2
  let p := tupleProbability hB k
  obtain ⟨hkL,hσ,hσ1,hσX,hz,hzr⟩ := hparams k hk'
  have hLp : 0 < L := zero_lt_one.trans_le (logScale_one_le hX)
  have hL1 := logScale_one_le hX
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hη : 0 ≤ η := Real.rpow_nonneg hLp.le _
  have hpSpan : p.HasSpanAtMost ((X:ℝ)*L^C) := by
    obtain ⟨u,hu⟩ := tupleProbability_span hB k (a := X) (D := X) (fun n hn ↦ by
      obtain ⟨h₁,h₂⟩ := data.target_interval (hBT hn)
      exact ⟨h₁,by exact_mod_cast (show n-(X:ℤ) ≤ (X:ℤ) by omega)⟩)
    refine ⟨u,fun n hn ↦ (hu n hn).imp id (fun hh ↦ hh.trans ?_)⟩
    have hh := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 ≤ C by linarith)
    rw [Real.rpow_one] at hh
    have hLC : (k:ℝ) ≤ L^C := hkL.trans hh
    nlinarith only [mul_le_mul_of_nonneg_left hLC hX0.le]
  have hdiag := cutoff_diagonal hX ht₀ (C := C) hLdiag
  have hηK : J*B₀*X/L + η*(J*K*X*L^2) < m₀*X := by
    have hscale : G/L < m₀ := by
      rw [div_lt_iff₀ hLp]
      have h := mul_le_mul_of_nonneg_left hLG hm₀.le
      have he : m₀*(2*G/m₀+1) = 2*G+m₀ := by field_simp
      linarith only [he,h,hG,hm₀]
    have hηL : η*L^2 ≤ L⁻¹ := by
      dsimp only [η]
      rw [← Real.rpow_natCast L 2, Nat.cast_ofNat, ← Real.rpow_add hLp, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc
      _ ≤ J*B₀*X/L + J*K*X*L⁻¹ := by
        apply add_le_add_right
        have h := mul_le_mul_of_nonneg_left hηL (show 0 ≤ J*K*X by positivity)
        nlinarith only [h]
      _ = (G/L)*X := by dsimp only [G]; rw [div_eq_mul_inv]; ring
      _ < _ := mul_lt_mul_of_pos_right hscale hX0
  have hresult := energy_of_comparison Finset.univ (fun i ↦ (data.slot i).F)
    (fun i ↦ finiteTransform X ((data.slot i).branch.originalWeight Z))
    (fun i _ ↦ (data.slot i).F_lp) (fun i _ ↦ finiteTransform_memLp ..) B hB k hk hη
    (fun n hn ↦ by simpa only [neg_mul] using data.gap n (hBT hn))
    (by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc, J] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦ data.wholeCircle i)))
    hηK (M := M) ?_
  · have hsquare : σ^2 = L^(-10*(k:ℝ)) := by
      change (((L^(-5:ℝ))^k)^2 : ℝ) = _
      rw [← Real.rpow_natCast (L^(-5:ℝ)) k, ← Real.rpow_mul hLp.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hLp.le]
      congr 1
      push_cast
      ring
    refine hresult.le.trans' ?_
    dsimp only [M]
    rw [hsquare, mul_assoc ((B.card:ℝ)^(2*k)), mul_assoc ((X:ℝ)^(-t)), ← Real.rpow_add hLp]
    dsimp only [L]
    ring_nf
    exact le_rfl
  · intro hp
    have hp0 : p.squareMass ≤ (X:ℝ)^(-t) := hp.trans (by
      have hq := pow_le_one₀ hσ.le hσ1 (n := 2)
      have hL' := Real.rpow_le_one_of_one_le_of_nonpos hL1 (show -rowThresholdExponent C-1 ≤ 0 by
        unfold rowThresholdExponent; linarith)
      dsimp only [M]
      have hcut := mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg hX0.le (-t))
      rw [mul_one] at hcut
      have hn := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hX0.le (-t))
      rw [mul_one] at hn
      exact (mul_le_mul_of_nonneg_right hcut (sq_nonneg σ)).trans hn)
    have hpdiag : p.squareMass ≤ σ^2*(4*(Z:ℝ)*L^rowThresholdExponent C)⁻¹ := hp.trans (by
      dsimp only [M,Z]
      rw [mul_comm (σ^2)]
      exact mul_le_mul_of_nonneg_right hdiag (sq_nonneg _))
    have hsides : (σ^2)⁻¹*L^shortSideExponent C ≤ z/2 := by
      dsimp only [z]
      rw [Real.rpow_add hLp, Real.rpow_one]
      have hh := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ (σ^2)⁻¹*L^shortSideExponent C by positivity)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      nlinarith only [hh]
    calc
      _ ≤ ∑ _i : ι, B₀*X/L := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨D,hD⟩ := hdec z hz hzr (data.slot i)
        have hf := data.freeSpectrum i p σ z hpSpan hσ hσ1 hσX hp rfl
        change D.free = productFreePart (data.slot i).branch z ((X:ℝ)^r) (roughCutoff X t) at hD
        rw [← hD] at hf
        have hσi : (σ^2)⁻¹ ≤ L^(2*C)*(X:ℝ)^s := hσX.trans (le_mul_of_one_le_left
          (Real.rpow_nonneg hX0.le s) (Real.one_le_rpow hL1 (by linarith)))
        have hlow : (σ^2)⁻¹*σ^2 ≤ L^(2*C) := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')]
          exact Real.one_le_rpow hL1 (by linarith)
        exact hmixed Z (data.slot i) z σ (σ^2) D p hpSpan hp0 hpdiag hσ hσ1 hσi
          (sq_pos_of_pos hσ) (pow_le_one₀ hσ.le hσ1) hσX hlow hsides hf
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; dsimp only [J]; ring

#print axioms l23_localEnergy

end
end GoldbachT12.Endpoint
