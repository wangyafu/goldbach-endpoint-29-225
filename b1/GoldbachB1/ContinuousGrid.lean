import GoldbachB1.ContinuousSpectrum
import GoldbachT12.L15.StepWindows
import GoldbachT12.L16.Decomposition

/-! Transfer squared Fourier estimates from a uniform grid to continuous circle cells. -/

open Finset MeasureTheory Set

namespace GoldbachT12.B1

open L15 L16

noncomputable section

def meshPoint (P k : ℕ) : ℝ := (k : ℝ) / P

def meshCell (P k : ℕ) : Set ℝ := Ico (meshPoint P k) (meshPoint P (k + 1))

theorem meshCell_length {P : ℕ} (hP : 0 < P) (k : ℕ) :
    volume.real (meshCell P k) = 1 / (P : ℝ) := by
  rw [Measure.real, meshCell, Real.volume_Ico]
  simp only [meshPoint, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ) / P)]

theorem meshCell_subset {P k : ℕ} (hP : 0 < P) (hk : k < P) :
    meshCell P k ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hlast : meshPoint P (k + 1) ≤ 1 := by
    apply (div_le_one hp).mpr
    exact_mod_cast (show k + 1 ≤ P by omega)
  exact ⟨(by unfold meshPoint; positivity : 0 ≤ meshPoint P k).trans hx.1, hx.2.trans_le hlast⟩

theorem meshCell_distance {P k : ℕ} {x : ℝ} (hx : x ∈ meshCell P k) :
    |x - meshPoint P k| ≤ 1 / (P : ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hu : x < meshPoint P k + 1 / (P : ℝ) := by
    simpa only [meshPoint, Nat.cast_add, Nat.cast_one, add_div] using hx.2
  linarith only [hu]

theorem meshCell_index {P k : ℕ} (hP : 0 < P) {x : ℝ} (hx : x ∈ meshCell P k) :
    ⌊(P : ℝ) * x⌋₊ = k := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hlo : (k : ℝ) ≤ (P : ℝ) * x := by
    simpa only [mul_comm (P : ℝ) x] using (div_le_iff₀ hp).mp hx.1
  have hhi : (P : ℝ) * x < (k : ℝ) + 1 := by
    simpa only [mul_comm (P : ℝ) x, Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hp).mp hx.2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hlo)).mpr ⟨hlo, hhi⟩

theorem meshCell_cover {P : ℕ} (hP : 0 < P) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ⌊(P : ℝ) * x⌋₊ ∈ range P ∧ x ∈ meshCell P ⌊(P : ℝ) * x⌋₊ := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  let k := ⌊(P : ℝ) * x⌋₊
  have hlo : (k : ℝ) ≤ (P : ℝ) * x := Nat.floor_le (mul_nonneg hp.le hx.1)
  have hhi : (P : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : (k : ℝ) < (P : ℝ) := hlo.trans_lt (by simpa using mul_lt_mul_of_pos_left hx.2 hp)
  refine ⟨mem_range.mpr (by exact_mod_cast hk), ?_, ?_⟩
  · change meshPoint P k ≤ x
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm (P : ℝ) x] using hlo)
  · change x < meshPoint P (k + 1)
    exact (lt_div_iff₀ hp).mpr (by simpa only [mul_comm (P : ℝ) x, Nat.cast_add, Nat.cast_one] using hhi)

theorem meshCell_pairwise {P : ℕ} (hP : 0 < P) : Pairwise (fun k l ↦ Disjoint (meshCell P k) (meshCell P l)) := by
  intro k l hkl
  exact Set.disjoint_left.mpr fun _ hk hl ↦ hkl ((meshCell_index hP hk).symm.trans (meshCell_index hP hl))

theorem phase_coe_sub_le (n : ℕ) (x y : ℝ) :
    ‖phase n (x : Torus) - phase n (y : Torus)‖ ≤ 2 * Real.pi * n * |x - y| := by
  have he (z : ℝ) : phase (n : ℤ) (z : Torus) =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ)) := by
    rw [phase, fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hadd : phase (n : ℤ) (x : Torus) =
      phase (n : ℤ) (y : Torus) * phase (n : ℤ) ((x - y : ℝ) : Torus) := by
    rw [he x, he y, he (x - y), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hadd, ← mul_sub_one, norm_mul, norm_phase, one_mul, he (x - y)]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))])

theorem finiteTransform_coe_sub_le (N : ℕ) (w : ℕ → ℂ) (x y : ℝ) :
    ‖finiteTransform N w (x : Torus) - finiteTransform N w (y : Torus)‖ ≤
      (2 * Real.pi * (N : ℝ) * |x - y|) * ∑ n ∈ Ioc 0 N, ‖w n‖ := by
  simp only [finiteTransform, ← sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
  rw [norm_mul]
  have hb := (phase_coe_sub_le n x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnN (by positivity : 0 ≤ 2 * Real.pi)) (abs_nonneg (x - y)))
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Uniform pointwise sampling error costs only its square times the covered
measure. No factor proportional to the number of grid cells is lost. -/
theorem squareIntegral_mesh_cover {P : ℕ} (hP : 0 < P) {E : Finset ℕ}
    (hE : E ⊆ range P) {U : Set Torus} (hU : MeasurableSet U)
    {F : Torus → ℂ} (hF : Continuous F) {ε : ℝ} (hε : 0 ≤ ε)
    (hcover : ∀ x ∈ liftCircleSet U, ∃ k ∈ E, x ∈ meshCell P k)
    (herr : ∀ k ∈ E, ∀ x ∈ meshCell P k, ‖F (x : Torus) - F ((meshPoint P k : ℝ) : Torus)‖ ≤ ε) :
    squareIntegral U F ≤
      2 * ((∑ k ∈ E, ‖F ((meshPoint P k : ℝ) : Torus)‖ ^ 2) / (P : ℝ)) + 2 * ε ^ 2 := by
  let G (x : ℝ) := ‖F (x : Torus)‖ ^ 2
  let R := ⋃ k ∈ E, meshCell P k
  have hR : R ⊆ Ico (0 : ℝ) 1 := by
    simp only [R, Set.iUnion_subset_iff]
    exact fun k hk ↦ meshCell_subset hP (mem_range.mp (hE hk))
  have hcont : Continuous G := ((hF.comp (AddCircle.continuous_mk' (1 : ℝ))).norm.pow 2)
  have hInt : IntegrableOn G (Ico (0 : ℝ) 1) := hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hUR : liftCircleSet U ⊆ R := by
    intro x hx
    obtain ⟨k, hk, hcell⟩ := hcover x hx
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hcell⟩⟩
  have hMeasure : (E.card : ℝ) / (P : ℝ) ≤ 1 := by
    apply (div_le_one (Nat.cast_pos.mpr hP)).mpr
    exact_mod_cast ((Finset.card_le_card hE).trans_eq (card_range P))
  calc
    squareIntegral U F = ∫ x in liftCircleSet U, G x :=
      (integral_liftCircleSet hU (hF.norm.pow 2).measurable).symm
    _ ≤ ∫ x in R, G x := setIntegral_mono_set (hInt.mono_set hR)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hUR.eventuallyLE
    _ = ∑ k ∈ E, ∫ x in meshCell P k, G x := by
      apply integral_biUnion_finset (μ := volume) (s := meshCell P)
      · exact fun _ _ ↦ measurableSet_Ico
      · exact fun _ _ _ _ hne ↦ meshCell_pairwise hP hne
      · exact fun k hk ↦ hInt.mono_set (meshCell_subset hP (mem_range.mp (hE hk)))
    _ ≤ ∑ k ∈ E, 2 * (‖F ((meshPoint P k : ℝ) : Torus)‖ ^ 2 + ε ^ 2) / (P : ℝ) := by
      refine sum_le_sum fun k hk ↦ ?_
      let c := 2 * (‖F ((meshPoint P k : ℝ) : Torus)‖ ^ 2 + ε ^ 2)
      have hci : IntegrableOn (fun _ : ℝ ↦ c) (meshCell P k) :=
        continuous_const.integrableOn_Icc.mono_set
          ((meshCell_subset hP (mem_range.mp (hE hk))).trans Ico_subset_Icc_self)
      refine (setIntegral_mono_on (hInt.mono_set (meshCell_subset hP (mem_range.mp (hE hk))))
        hci measurableSet_Ico (fun x hx ↦ ?_)).trans_eq ?_
      · let y : Torus := meshPoint P k
        have ht : ‖F (x : Torus)‖ ≤ ‖F y‖ + ε := by
          have he : F (x : Torus) = F y + (F (x : Torus) - F y) := by abel
          calc
            _ = ‖F y + (F (x : Torus) - F y)‖ := congrArg norm he
            _ ≤ ‖F y‖ + ‖F (x : Torus) - F y‖ := norm_add_le _ _
            _ ≤ _ := add_le_add_right (herr k hk x hx) _
        change ‖F (x : Torus)‖ ^ 2 ≤ c
        exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by dsimp only [c, y]; nlinarith [sq_nonneg (‖F y‖ - ε)])
      · rw [setIntegral_const, smul_eq_mul, meshCell_length hP]
        dsimp only [c]
        ring
    _ = 2 * ((∑ k ∈ E, ‖F ((meshPoint P k : ℝ) : Torus)‖ ^ 2) / (P : ℝ)) +
        (2 * ε ^ 2) * ((E.card : ℝ) / P) := by
      simp only [mul_add, add_div, sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (by positivity) hMeasure) _

/-- The cell of a point of a step window must have its grid endpoint in a
window enlarged by `d/P`, capped at the radius of the circle. -/
theorem meshPoint_mem_stepWindow {P k d : ℕ} {x w : ℝ} (hx : x ∈ meshCell P k)
    (hw : (x : Torus) ∈ stepWindow d w) :
    ((meshPoint P k : ℝ) : Torus) ∈ stepWindow d (min (1 / 2) (w + (d : ℝ) / P)) := by
  let y : ℝ := meshPoint P k
  have hhalf : ‖d • (y : Torus)‖ ≤ 1 / 2 := by
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := d • (y : Torus)) one_ne_zero
  have hsmall : ‖((y - x : ℝ) : Torus)‖ ≤ |x - y| := by
    rw [abs_sub_comm x y, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  refine le_min hhalf ?_
  rw [show (y : Torus) = (x : Torus) + ((y - x : ℝ) : Torus) by rw [AddCircle.coe_sub]; abel, nsmul_add]
  refine (norm_add_le _ _).trans (add_le_add hw ?_)
  calc
    _ ≤ (d : ℝ) * ‖((y - x : ℝ) : Torus)‖ := norm_nsmul_le
    _ ≤ (d : ℝ) * (1 / (P : ℝ)) := mul_le_mul_of_nonneg_left (hsmall.trans (meshCell_distance hx)) (Nat.cast_nonneg _)
    _ = _ := by ring

#print axioms meshCell_cover
#print axioms finiteTransform_coe_sub_le
#print axioms squareIntegral_mesh_cover
#print axioms meshPoint_mem_stepWindow

end

end GoldbachT12.B1
