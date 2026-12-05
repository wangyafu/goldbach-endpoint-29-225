import GoldbachT12.L15_PrimeSchurClosure
import GoldbachT12.Endpoint.GrowthParameters

/-! Inserting the actual L16 and L22 rectangles into the L15 mixed-integral estimate. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.Endpoint

open L15 L16 L22

noncomputable section

abbrev RectangleIndex := ℕ × (ℕ × ℕ)

structure CenteredSlot (d b X Z : ℕ) (C K ρ t δ e A : ℝ) where
  branch : RoughPrimeBranch d b
  scale_bound : ‖branch.scale‖ ≤ A*logScale X
  chart : WideFareyChart X
  F : Torus → ℂ
  Fd : ℕ → Torus → ℂ
  F_measurable : Measurable F
  F_lp : MemLp F 2 haar
  Fd_lp : ∀ d : ℕ, 0 < d → d ≤ X → MemLp (Fd d) 2 haar
  total_square : squareIntegral Set.univ F + squareIntegral Set.univ
    (finiteTransform X (branch.originalWeight Z)) ≤ K*X*logScale X^C
  low_square : squareIntegral {α | chart.toFareyChart.height α < (X:ℝ)^ρ} F ≤ K*(X:ℝ)^(1-δ)
  envelope : ∀ d : ℕ, 0 < d → d ≤ X → ∀ α, (X:ℝ)^ρ ≤ chart.toFareyChart.height α →
    ‖F α-Fd d α‖ ≤ amplitudeEnvelope chart.toFareyChart K e α
  windows : ∀ d : ℕ, 0 < d → d ≤ X → ∀ w : ℝ, (d:ℝ)/X ≤ w → w ≤ 1/2 →
    squareIntegral (stepWindow d w) (Fd d) ≤ K*X*logScale X^C*(w+(X:ℝ)^(-t))

theorem continuous_finiteTransform (X : ℕ) (w : ℕ → ℂ) : Continuous (finiteTransform X w) :=
  continuous_finsetSum _ (fun n _ ↦ continuous_const.mul (L15.continuous_phase (n:ℤ)))

theorem finiteTransform_memLp (X : ℕ) (w : ℕ → ℂ) : MemLp (finiteTransform X w) 2 haar :=
  (continuous_finiteTransform X w).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem squareIntegral_add_le (U : Set Torus) {F H : Torus → ℂ} (hF : MemLp F 2 haar) (hH : MemLp H 2 haar) :
    squareIntegral U (fun α ↦ F α+H α) ≤ 2*(squareIntegral U F+squareIntegral U H) := by
  let f := hF.integrable_norm_pow (by decide : (2:ℕ)≠0)
  let h := hH.integrable_norm_pow (by decide : (2:ℕ)≠0)
  unfold squareIntegral
  rw [← integral_add f.integrableOn h.integrableOn, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)) ((f.add h).const_mul 2).integrableOn
  refine Filter.Eventually.of_forall fun α ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  change (‖F α‖+‖H α‖)^2 ≤ 2*(‖F α‖^2+‖H α‖^2)
  nlinarith only [sq_nonneg (‖F α‖-‖H α‖)]

private theorem rectangleCount_scaled {X b : ℕ} (hX : 1 ≤ X) {C K z Z : ℝ}
    (hC : 2 ≤ C) (hK : 9*(b:ℝ) ≤ K) : ((rectangleIndices b X z Z).card:ℝ) ≤ K*logScale X^C := by
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) (Nat.log 2 X))
    (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0))
  rw [Real.log_pow] at hlog
  have hL := logScale_one_le hX
  have hbase : (Nat.log 2 X:ℝ)+1 ≤ 3*logScale X := by
    linarith only [hlog, log_le_logScale hX, hL,
      mul_le_mul_of_nonneg_left log_two_ge_half (Nat.cast_nonneg (Nat.log 2 X))]
  have hcard : ((rectangleIndices b X z Z).card:ℝ) ≤ (b:ℝ)*((Nat.log 2 X:ℝ)+1)^2 := by
    exact_mod_cast l16_rectangle_count b X z Z
  refine hcard.trans ?_
  calc
    _ ≤ (b:ℝ)*(3*logScale X)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
    _ = (9*(b:ℝ))*logScale X^2 := by ring
    _ ≤ _ := mul_le_mul hK (by rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_le hL hC)
      (sq_nonneg _) ((by positivity : 0 ≤ 9*(b:ℝ)).trans hK)

def CenteredSlot.toSchurCore {d b X Z : ℕ} {C K ρ t δ e A : ℝ}
    (v : CenteredSlot d b X Z C K ρ t δ e A) (hX : 1 ≤ X) (p : ProbabilityWeight) {σ z : ℝ} (hσ : σ ≤ 1)
    (hspan : p.HasSpanAtMost ((X:ℝ)*logScale X^C)) (hmass : p.squareMass ≤ (X:ℝ)^(-t))
    (E : Torus → ℂ) (hE : squareIntegral (S' p σ ρ v.chart.toFareyChart) E ≤ K*X*logScale X^(-C-4))
    (hdecomp : ∀ α, finiteTransform X (v.branch.originalWeight Z) α = E α +
      ∑ j ∈ rectangleIndices b X z Z, (v.branch.signedRectangle X z Z j).value α)
    (hC : 2 ≤ C) (hCL : (2^(2*d)-1:ℕ)+3 ≤ 2*C) (hK1 : 1 ≤ K) (hK : 9*(b:ℝ) ≤ K)
    (hL8 : 8 ≤ logScale X) (hLA : 2*A^2 ≤ logScale X) : PrimeSchurCore RectangleIndex X C K ρ t t δ e where
  chart := v.chart
  p := p
  σ := σ
  σ_max := hσ
  span := hspan
  mass := hmass
  F := v.F
  Fd := v.Fd
  W := finiteTransform X (v.branch.originalWeight Z)
  E := E
  F_measurable := v.F_measurable
  F_lp := v.F_lp
  W_lp := finiteTransform_memLp ..
  Fd_lp := v.Fd_lp
  total_square := v.total_square
  low_square := v.low_square
  envelope := v.envelope
  windows := v.windows
  thin_square := hE
  indices := rectangleIndices b X z Z
  rectangles := v.branch.signedRectangle X z Z
  decompose := hdecomp
  count := rectangleCount_scaled hX hC hK
  rectangle_size := by
    intro i hi
    have h := (l16_rectangle_budgets v.branch hX v.scale_bound hi).1
    exact (by exact_mod_cast h : (((v.branch.signedRectangle X z Z i).M:ℝ)*(v.branch.signedRectangle X z Z i).N) ≤ X).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg X))
  mode_mass := by
    intro i hi
    have hL := logScale_one_le hX
    refine (l16_rectangle_budgets v.branch hX v.scale_bound hi).2.2.2.2.1.trans ?_
    exact (by nlinarith only [mul_le_mul_of_nonneg_right hL8 (zero_le_one.trans hL)] : 8*logScale X ≤ logScale X^2).trans
      (by rw [← Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_le hL hC)
  long_mass := by
    intro i hi m _
    let M := ((v.branch.signedRectangle X z Z i).M:ℝ)
    let L := logScale X
    let G : ℕ := 2^(2*d)-1
    have hL := logScale_one_le hX
    have hLp := zero_lt_one.trans_le hL
    have h := (l16_rectangle_budgets v.branch hX v.scale_bound hi).2.2.2.2.2.2 m
    refine h.trans ?_
    change (A*L)^2*(2*M)*L^G ≤ M*(L^C)^2
    calc
      _ = M*(2*A^2)*(L^2*L^G) := by ring
      _ ≤ M*L*(L^2*L^G) := by gcongr
      _ = M*L^((G:ℝ)+3) := by
        have hpow : L^(1:ℝ)*(L^(2:ℝ)*L^(G:ℝ)) = L^((G:ℝ)+3) := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          ring
        have hcast : ((2:ℕ):ℝ) = 2 := by norm_num
        rw [Real.rpow_one, ← hcast, Real.rpow_natCast L 2, Real.rpow_natCast L G] at hpow
        rw [mul_assoc, hpow]
      _ ≤ _ := by
        rw [← Real.rpow_natCast (L^C) 2, ← Real.rpow_mul hLp.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hL (by simpa only [G, Nat.cast_ofNat, mul_comm C] using hCL)
  short_bound := fun i hi m _ n _ ↦ (l16_rectangle_budgets v.branch hX v.scale_bound hi).2.2.2.2.2.1 m n |>.trans
    (Real.one_le_rpow (logScale_one_le hX) (by linarith))
  Y := Z

structure SlotDecomposition {d b X Z : ℕ} {C K ρ t δ e A : ℝ}
    (v : CenteredSlot d b X Z C K ρ t δ e A) (z : ℝ) where
  free : ℕ → ℂ
  error : ℕ → ℂ
  error_square : squareIntegral Set.univ (finiteTransform X error) ≤ K*X*logScale X^(-C-6)
  decompose : ∀ α, finiteTransform X (v.branch.originalWeight Z) α =
    finiteTransform X free α +
      (∑ j ∈ rectangleIndices b X z Z, (v.branch.signedRectangle X z Z j).value α) + finiteTransform X error α

private theorem absorb_decomposition_error {X : ℕ} (hX : 1 ≤ X) {C K E : ℝ}
    (hK : 1 ≤ K) (hEL : E ≤ logScale X) :
    E * X * logScale X^(-(C+7)) ≤ K*X*logScale X^(-C-6) := by
  let L := logScale X
  have hLp := zero_lt_one.trans_le (logScale_one_le hX)
  have hpow : L * L^(-(C+7)) = L^(-C-6) := by
    calc
      _ = L^(1:ℝ) * L^(-(C+7)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hLp]; congr 1; ring
  calc
    _ ≤ L * X * L^(-(C+7)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEL (Nat.cast_nonneg _)) (by positivity)
    _ = (X:ℝ)*L^(-C-6) := by rw [mul_comm L, mul_assoc, hpow]
    _ ≤ _ := by
      rw [mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (show 0 ≤ (X:ℝ)*L^(-C-6) by positivity)

theorem l17_slotDecomposition (d b : ℕ) (hb : 0 < b) {C K ρ t δ e A D : ℝ}
    (hC : 2 ≤ C) (hK : 1 ≤ K) (ht : 0 < t) (hD : 0 < D) (hA : 0 ≤ A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ X : ℕ in atTop, ∀ v : CenteredSlot d b X ⌈(2*(X:ℝ))^t⌉₊ C K ρ t δ e A,
      ∃ s : SlotDecomposition v (logScale X^D), s.free =
        freePart (logScale X^D) ⌈C₁*Real.log (logScale X)⌉₊ b v.branch.slot (v.branch.coefficient ⌈(2*(X:ℝ))^t⌉₊) := by
  obtain ⟨C₁,hC₁,E,hE,h⟩ := l16_primeStopping d b hb ht hD (B := C+7) (by linarith) hA
  refine ⟨C₁,hC₁,?_⟩
  filter_upwards [h,tendsto_logScale.eventually_ge_atTop E,eventually_ge_atTop (1:ℕ)] with X h hEL hX
  intro v
  obtain ⟨hdec,herr,_⟩ := h v.branch v.scale_bound
  refine ⟨⟨_,v.branch.thinError (logScale X^D) _ _,?_,hdec⟩,rfl⟩
  rw [squareIntegral, Measure.restrict_univ]
  exact herr.trans (absorb_decomposition_error hX hK hEL)

theorem l23_slotDecomposition (d b : ℕ) (hb : 0 < b) {C K ρ t δ e A r : ℝ}
    (hC : 2 ≤ C) (hK : 1 ≤ K) (ht : 0 < t) (hr : 0 < r) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ (z : ℝ), 2 ≤ z →
      Real.log z ≤ c*Real.log X*Real.log (Real.log (logScale X))/Real.log (logScale X) →
      ∀ v : CenteredSlot d b X ⌈(2*(X:ℝ))^t⌉₊ C K ρ t δ e A,
        ∃ s : SlotDecomposition v z, s.free = productFreePart v.branch z ((X:ℝ)^r) ⌈(2*(X:ℝ))^t⌉₊ := by
  obtain ⟨c,hc,E,hE,h⟩ := l22_productTruncation d b hb hr ht (B := C+7) (by linarith) hA
  refine ⟨c,hc,?_⟩
  filter_upwards [h,tendsto_logScale.eventually_ge_atTop E,eventually_ge_atTop (1:ℕ)] with X h hEL hX
  intro z hz hzr v
  obtain ⟨hdec,herr⟩ := h _ z (Nat.le_ceil _) hz hzr v.branch v.scale_bound
  refine ⟨⟨_,productError v.branch z ((X:ℝ)^r) _,?_,hdec⟩,rfl⟩
  rw [squareIntegral, Measure.restrict_univ]
  exact herr.trans (absorb_decomposition_error hX hK hEL)

theorem l17_l23_mixed_of_freeSpectrum (d b : ℕ) {C K ρ t δ e A s : ℝ}
    (hC : 2 ≤ C) (hCL : (2^(2*d)-1:ℕ)+3 ≤ 2*C) (hK : 1 ≤ K) (hKB : 9*(b:ℝ) ≤ K)
    (hst : s < t) (hδ : 0 < δ) (hρ : 2*e+s < ρ) (ht : 2*e+s < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ (Z : ℕ) (v : CenteredSlot d b X Z C K ρ t δ e A)
      (z σ q : ℝ) (D : SlotDecomposition v z) (p : ProbabilityWeight),
      p.HasSpanAtMost ((X:ℝ)*logScale X^C) → p.squareMass ≤ (X:ℝ)^(-t) →
      p.squareMass ≤ q*(4*(Z:ℝ)*logScale X^rowThresholdExponent C)⁻¹ →
      0 < σ → σ ≤ 1 → (σ^2)⁻¹ ≤ logScale X^(2*C)*(X:ℝ)^s →
      0 < q → q ≤ 1 → q⁻¹ ≤ (X:ℝ)^s → (σ^2)⁻¹*q ≤ logScale X^(2*C) →
      q⁻¹*logScale X^shortSideExponent C ≤ z/2 →
      squareIntegral (S' p σ ρ v.chart.toFareyChart) (finiteTransform X D.free) ≤ K*X*logScale X^(-C-6) →
      mixedIntegral (S p σ) v.F (finiteTransform X (v.branch.originalWeight Z)) ≤ B*X/logScale X := by
  obtain ⟨B,hB,h⟩ := l15_scaledPrimeSchurClosure RectangleIndex (by linarith : 1 ≤ C) hK hst hδ hρ ht
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ),tendsto_logScale.eventually_ge_atTop 8,
    tendsto_logScale.eventually_ge_atTop (2*A^2)] with X h hX hL hLA
  intro Z v z σ q D p hspan hmass hdiag hσ hσ' hσi hq hq1 hqi hlow hz hf
  let E : Torus → ℂ := fun α ↦ finiteTransform X D.free α + finiteTransform X D.error α
  let U := S' p σ ρ v.chart.toFareyChart
  have herr := (squareIntegral_mono (finiteTransform_memLp X D.error) (Set.subset_univ U)).trans D.error_square
  have hE : squareIntegral U E ≤ K*X*logScale X^(-C-4) := by
    have h := (squareIntegral_add_le U (finiteTransform_memLp X D.free) (finiteTransform_memLp X D.error)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hf herr) (by norm_num))
    have hLp := zero_lt_one.trans_le (logScale_one_le hX)
    refine h.trans ?_
    have hp : 4 ≤ logScale X^2 := by nlinarith [sq_nonneg (logScale X-8)]
    calc
      _ = (K*X*logScale X^(-C-6))*4 := by ring
      _ ≤ (K*X*logScale X^(-C-6))*logScale X^2 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_add hLp]; congr 2; ring
  let core := v.toSchurCore hX p hσ' hspan hmass E hE (fun α ↦ by rw [D.decompose]; dsimp only [E]; ring)
    hC hCL hK hKB hL hLA
  let data : ScaledPrimeSchurData RectangleIndex X C K ρ t t δ e s :=
    { core with
      σ_pos := hσ
      σ_inv := hσi
      rowScale := q
      rowScale_pos := hq
      rowScale_le_one := hq1
      rowScale_inv := hqi
      low_factor := hlow
      short_scales := fun j hj ↦ by
        have h := l16_rectangle_budgets v.branch hX v.scale_bound hj
        exact ⟨hz.trans h.2.1.le,h.2.2.1.le⟩
      diagonal_mass := hdiag }
  exact h data

#print axioms rectangleCount_scaled
#print axioms CenteredSlot.toSchurCore
#print axioms l17_slotDecomposition
#print axioms l23_slotDecomposition
#print axioms l17_l23_mixed_of_freeSpectrum

end
end GoldbachT12.Endpoint
