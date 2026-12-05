import GoldbachB1.DS6CompactModel
import GoldbachB1.SumLineCoefficient

/-! The clipped compact certificate gives the actual centered coefficient gap on few sums. -/

open Filter Finset Goldbach Goldbach.DS6
open scoped Classical

namespace GoldbachT12.B1

open Endpoint L16

noncomputable section

def signedCenteredTransform (b : Branch) (p : SRParams) (X : ℕ) : Torus → ℂ :=
  finiteTransform (Y X) (fun q ↦ (b.coefficient : ℂ) * b.center p X q)

def decomposedTransform (b : Branch) (X : ℕ) : Torus → ℂ :=
  finiteTransform X (fun q ↦ (b.decomposed X q : ℂ))

private theorem branchModelValue_physical (b : Branch) (p : SRParams) (X n : ℕ) :
    physicalProduct (Icc 1 (Y X)) (Icc 1 (Y X)) (fun q : ℕ ↦ (q : ℤ)) (fun q : ℕ ↦ (q : ℤ))
      (fun q ↦ b.profile X q * modelR (srR₀ X p) q) (b.decomposed X) n = b.modelValue p X n := by
  cases hs : b.slot with
  | left =>
    rw [physicalProduct_nat_swap, physicalProduct_nat_convolution]
    simp only [Branch.modelValue, Branch.correlation, hs, addCount, Complex.re_sum, dsWC,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  | right =>
    rw [physicalProduct_nat_convolution]
    simp only [Branch.modelValue, Branch.correlation, hs, addCount, Complex.re_sum, dsWC,
      ← Complex.ofReal_mul, Complex.ofReal_re]

/-- One positive few-representation threshold gives a negative centered
coefficient on the whole closed lower quarter for the actual clipped branches. -/
theorem compact225_clipped_fourierGap (H : DirichletLZerosOnLine) {μ : ℝ}
    (W : ClippedWitness Goldbach.DS6.Finite.compact225 μ) (p : SRParams) (hp : srNu p = 1 / 30) :
    let w := Goldbach.DS6.Finite.compact225
    let ρ := w.guardedProfiles H Goldbach.DS6.Finite.compact225_certificate W.mesh_pos
    let B := W.branches ρ
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ sumQuarter X threshold 0,
      coefficientGap univ (fun i ↦ signedCenteredTransform (B i) p X)
        (fun i ↦ decomposedTransform (B i) X) n ≤ -((w.margin : ℝ) / 20) * X := by
  let w := Goldbach.DS6.Finite.compact225
  let hc := Goldbach.DS6.Finite.compact225_certificate
  let ρ := w.guardedProfiles H hc W.mesh_pos
  let B := W.branches ρ
  let margin : ℝ := (w.margin : ℝ) / 10
  let M := tensorBudget (fun i => (w.termAt i).coefficient) W.leftBound W.rightBound
  have hMargin : 0 < margin := div_pos W.margin_pos (by norm_num)
  have hM : 0 ≤ M := sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (W.left_bound i).1.1 (W.right_bound i).1.1)
  obtain ⟨threshold, hThreshold, hApply⟩ := exists_fewSums_fourierGap (ι := w.GuardedIndex) hM hMargin
  refine ⟨threshold, hThreshold, ?_⟩
  have hPhysical := W.physicalKernel_nonpos hc ρ
  have hModel := compact225_clipped_modelLowerBound H W p hp
  filter_upwards [hPhysical, hModel, eventually_ge_atTop (32 : ℕ)] with X hPhysical hModel hX
  intro n hn
  obtain ⟨q, hq, he⟩ := mem_map.mp (mem_filter.mp hn).1
  change (q : ℤ) = n at he
  subst n
  obtain ⟨_, hEven, _⟩ := mem_filter.mp hq
  have hAnchor : sumQuarterAnchor X (0 : Fin 4) = X := by simp [sumQuarterAnchor]
  obtain ⟨_, _, hlo, hhi⟩ := sumQuarter_closed_anchor hX hn
  rw [hAnchor] at hlo hhi
  let a (i : w.GuardedIndex) (u : ℕ) := (B i).coefficient * (B i).whole X u
  let m (i : w.GuardedIndex) (u : ℕ) := (B i).coefficient * ((B i).profile X u * modelR (srR₀ X p) u)
  let b (i : w.GuardedIndex) (u : ℕ) := (B i).decomposed X u
  let swap (i : w.GuardedIndex) := match (B i).slot with | .left => true | .right => false
  have hKernel (u v : ℕ) :
      (∑ i, if swap i then b i u * a i v else a i u * b i v) = W.physicalKernel ρ X u v := by
    unfold ClippedWitness.physicalKernel
    refine sum_congr rfl fun i _ ↦ ?_
    cases hs : (B i).slot <;> simp [swap, a, b, hs, Branch.physicalValue, B] <;> ring
  have hLog : Real.log (X : ℝ) ^ 2 ≤ Real.log (q : ℝ) ^ 2 := by
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hXq : (X : ℝ) ≤ q := by exact_mod_cast hlo
    exact pow_le_pow_left₀ (Real.log_nonneg hXr) (Real.log_le_log (zero_lt_one.trans_le hXr) hXq) 2
  have hPrime (u v : ℕ) (hu : u.Prime) (hv : v.Prime) :
      (∑ i, if swap i then b i u * a i v else a i u * b i v) ≤ M * Real.log q ^ 2 := by
    rw [hKernel]
    exact (W.physicalKernel_prime_le ρ X hu hv).trans (mul_le_mul_of_nonneg_left hLog hM)
  have hLower : margin * X ≤ ∑ i,
      physicalProduct (Icc 1 (Y X)) (Icc 1 (Y X)) (fun u : ℕ ↦ (u : ℤ)) (fun u : ℕ ↦ (u : ℤ)) (m i) (b i) q := by
    have he (i : w.GuardedIndex) :
        physicalProduct (Icc 1 (Y X)) (Icc 1 (Y X)) (fun u : ℕ ↦ (u : ℤ)) (fun u : ℕ ↦ (u : ℤ)) (m i) (b i) q =
          (B i).coefficient * (B i).modelValue p X q := by
      dsimp only [m, b]
      rw [physicalProduct_const_mul_left, branchModelValue_physical]
    simp_rw [he]
    exact hModel q hEven hlo hhi
  have hGap := hApply (by omega : 2 ≤ X) (mem_filter.mp hn).1 (Y X) swap a m b
    (fun u v hOff ↦ by rw [hKernel]; exact hPhysical u v hOff) hPrime hLower
  have hCent (i : w.GuardedIndex) : finiteTransform (Y X) (fun u ↦ ((a i u - m i u : ℝ) : ℂ)) =
      signedCenteredTransform (B i) p X := by
    funext α
    unfold finiteTransform signedCenteredTransform
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' : u ∈ Icc 1 (Y X) := by
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hu
      exact mem_Icc.mpr ⟨by omega, h₂⟩
    simp only [a, m, Branch.center, hu', if_true, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hDecomp (i : w.GuardedIndex) : finiteTransform (Y X) (fun u ↦ (b i u : ℂ)) =
      decomposedTransform (B i) X := by
    unfold decomposedTransform
    apply finiteTransform_eq_of_support_le (show X ≤ Y X by unfold Y; omega)
    intro u hu _
    exact_mod_cast W.decomposed_zero_gt ρ i (by omega : 0 < X) hu
  simp_rw [hCent, hDecomp] at hGap
  have hMarginEq : -(margin / 2) = -((w.margin : ℝ) / 20) := by dsimp only [margin]; ring
  rw [hMarginEq] at hGap
  exact hGap

#print axioms compact225_clipped_fourierGap

end

end GoldbachT12.B1
