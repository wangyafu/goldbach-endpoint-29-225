import GoldbachB1.SquareSpectrumSum
import GoldbachT12.Endpoint.BranchClosure

/-! Compare the two spectral normalizations and combine the resulting bounds. -/

open Filter Finset MeasureTheory

namespace GoldbachT12.B1

open Endpoint L15 L16

theorem eventually_spectrumWeight_calibration {C t q s : ℝ} (hC : 0 ≤ C) (hqs : q ≤ s) :
    ∀ᶠ X : ℕ in atTop, ∀ (p : ProbabilityWeight) {η : ℝ},
      p.HasSpanAtMost ((X : ℝ) * logScale X ^ C) → p.squareMass ≤ (X : ℝ) ^ (-t) * η ^ 2 →
      0 < η → η ≤ 1 → (η ^ 2)⁻¹ ≤ (X : ℝ) ^ q →
      p.HasSpanAtMost ((X : ℝ) ^ 2) ∧ (η ^ 2)⁻¹ * p.squareMass ≤ (X : ℝ) ^ (-t) ∧
        η⁻¹ ≤ (X : ℝ) ^ s * logScale X ^ C := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    logScale_power_bound (r := C) (e := 1) (η := 1) hC one_pos one_pos] with X hX hXL
  intro p η hspan hmass hη hη₁ hηq
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hL := logScale_one_le hX
  obtain ⟨b, hb⟩ := hspan
  have hXL' : logScale X ^ C ≤ X := by simpa only [one_mul, Real.rpow_one] using hXL
  have hspan' : (X : ℝ) * logScale X ^ C ≤ (X : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hXL' (Nat.cast_nonneg X)
  refine ⟨⟨b, fun n hn ↦ (hb n hn).imp id (fun h ↦ h.trans hspan')⟩, ?_, ?_⟩
  · calc
      _ ≤ (η ^ 2)⁻¹ * ((X : ℝ) ^ (-t) * η ^ 2) :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr (sq_nonneg _))
      _ = _ := by rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hη.ne'), mul_one]
  · have he : η ^ 2 ≤ η := by simpa only [pow_two] using mul_le_of_le_one_right hη.le hη₁
    calc
      _ ≤ (η ^ 2)⁻¹ := (inv_le_inv₀ hη (sq_pos_of_pos hη)).mpr he
      _ ≤ (X : ℝ) ^ q := hηq
      _ ≤ (X : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hx₁ hqs
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL hC)

theorem eventually_squareIntegral_sum_add_le {ι : Type*} (J : Finset ι) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (U : Set Torus) (F : ι → Torus → ℂ) (P : Torus → ℂ),
      (∀ j ∈ J, MemLp (F j) 2 haar) → MemLp P 2 haar →
      (∀ j ∈ J, squareIntegral U (F j) ≤ X * logScale X ^ (-(B + 1))) →
      squareIntegral U P ≤ X * logScale X ^ (-(B + 1)) →
      squareIntegral U (fun α ↦ (∑ j ∈ J, F j α) + P α) ≤ X * logScale X ^ (-B) := by
  let N : ℝ := J.card
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_logScale.eventually_ge_atTop (2 * (N ^ 2 + 1))] with X hX hNL
  intro U F P hF hP hsingle hpaired
  let W := fun α ↦ ∑ j ∈ J, F j α
  let L := logScale X
  let M := (X : ℝ) * L ^ (-(B + 1))
  have hLp := zero_lt_one.trans_le (logScale_one_le hX)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hLp.le _)
  have hw : squareIntegral U W ≤ N ^ 2 * M := by
    simpa only [W, N, one_mul, norm_one, sum_const, nsmul_eq_mul, mul_one] using
      squareIntegral_sum_mul_le J U (fun _ ↦ 1) F hF hsingle
  have hWLp : MemLp W 2 haar := memLp_finsetSum J hF
  calc
    _ ≤ 2 * (squareIntegral U W + squareIntegral U P) := squareIntegral_add_le U hWLp hP
    _ ≤ 2 * (N ^ 2 * M + M) := mul_le_mul_of_nonneg_left (add_le_add hw hpaired) (by norm_num)
    _ = 2 * (N ^ 2 + 1) * M := by ring
    _ ≤ L * M := mul_le_mul_of_nonneg_right hNL hM
    _ = _ := by
      have hpow : L * L ^ (-(B + 1)) = L ^ (-B) := by
        calc
          _ = L ^ (1 : ℝ) * L ^ (-(B + 1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hLp, show (1 : ℝ) + -(B + 1) = -B by ring]
      change L * ((X : ℝ) * L ^ (-(B + 1))) = (X : ℝ) * L ^ (-B)
      rw [mul_left_comm L, hpow]

/-- Summing the absolute coefficient budgets over mesh intervals costs
one factor `X ^ ξ`. The pair of prefix factors costs `X ^ θ`. -/
theorem frozenMesh_coeff_sum_le {ι τ : Type*} [Fintype ι] (S : Finset τ)
    (c : (Σ _ : ι, τ) → ℂ) {X L A θ ξ : ℝ} (hX : 0 < X) (hA : 0 ≤ A)
    (hcount : (Fintype.card ι : ℝ) ≤ 3 * X ^ ξ)
    (hcell : ∀ j, (∑ i ∈ S, ‖c ⟨j, i⟩‖) ≤ A * L ^ 4 * (X ^ (θ / 2)) ^ 2) :
    (∑ j ∈ (univ : Finset ι).sigma (fun _ ↦ S), ‖c j‖) ≤ 3 * A * L ^ 4 * X ^ (θ + ξ) := by
  simp only [sum_sigma]
  refine (sum_le_sum (fun j _ ↦ hcell j)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
  have hθ : (X ^ (θ / 2)) ^ 2 = X ^ θ := by
    rw [← Real.rpow_natCast (X ^ (θ / 2)) 2, ← Real.rpow_mul hX.le]
    congr 1
    push_cast
    ring
  rw [hθ, Real.rpow_add hX θ ξ]
  ring

theorem finiteTransform_freezing_split (X : ℕ) (w frozen : ℕ → ℂ) :
    finiteTransform X w = fun α ↦
      finiteTransform X frozen α + finiteTransform X (fun n ↦ w n - frozen n) α := by
  funext α
  simp only [finiteTransform, sub_mul, sum_sub_distrib]
  ring

theorem squareIntegral_frozen_sum_add_le {ι : Type*} (J : Finset ι) (U : Set Torus)
    (c : ι → ℂ) (T : ι → Torus → ℂ) (frozen error : Torus → ℂ)
    {X L A F E u e δ : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hfrozen : frozen = fun α ↦ ∑ j ∈ J, c j * T j α)
    (hfLp : MemLp frozen 2 haar) (heLp : MemLp error 2 haar)
    (hT : ∀ j ∈ J, MemLp (T j) 2 haar)
    (hcoeff : (∑ j ∈ J, ‖c j‖) ≤ A * L ^ 4 * X ^ u)
    (hboxes : ∀ j ∈ J, squareIntegral U (T j) ≤ F * X ^ (1 - e))
    (herror : squareIntegral U error ≤ E * X ^ (1 - δ)) :
    squareIntegral U (fun α ↦ frozen α + error α) ≤
      (2 * (A ^ 2 * F + E)) * L ^ 8 * X ^ (1 - min (e - 2 * u) δ) := by
  let d := e - 2 * u
  let ε := min d δ
  have hx := zero_lt_one.trans_le hX
  have hL₀ := zero_le_one.trans hL
  have hpow : (X ^ u) ^ 2 * X ^ (1 - e) = X ^ (1 - d) := by
    rw [← Real.rpow_natCast (X ^ u) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    dsimp only [d]
    push_cast
    ring
  have hf : squareIntegral U frozen ≤ A ^ 2 * F * L ^ 8 * X ^ (1 - d) := by
    rw [hfrozen]
    calc
      _ ≤ (∑ j ∈ J, ‖c j‖) ^ 2 * (F * X ^ (1 - e)) := squareIntegral_sum_mul_le J U c T hT hboxes
      _ ≤ (A * L ^ 4 * X ^ u) ^ 2 * (F * X ^ (1 - e)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) hcoeff 2) (by positivity)
      _ = A ^ 2 * F * L ^ 8 * ((X ^ u) ^ 2 * X ^ (1 - e)) := by ring
      _ = _ := by rw [hpow]
  have hd' : X ^ (1 - d) ≤ X ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (sub_le_sub_left (min_le_left d δ) 1)
  have hδ' : X ^ (1 - δ) ≤ X ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hX (sub_le_sub_left (min_le_right d δ) 1)
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have he' : squareIntegral U error ≤ E * L ^ 8 * X ^ (1 - ε) := by
    calc
      _ ≤ E * X ^ (1 - δ) := herror
      _ ≤ E * X ^ (1 - ε) := mul_le_mul_of_nonneg_left hδ' hE
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hE (one_le_pow₀ hL)) (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ 2 * (squareIntegral U frozen + squareIntegral U error) := squareIntegral_add_le U hfLp heLp
    _ ≤ 2 * (A ^ 2 * F * L ^ 8 * X ^ (1 - ε) + E * L ^ 8 * X ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add hf' he') (by norm_num)
    _ = _ := by dsimp only [ε, d]; ring

#print axioms eventually_spectrumWeight_calibration
#print axioms eventually_squareIntegral_sum_add_le
#print axioms frozenMesh_coeff_sum_le
#print axioms finiteTransform_freezing_split
#print axioms squareIntegral_frozen_sum_add_le

end GoldbachT12.B1
