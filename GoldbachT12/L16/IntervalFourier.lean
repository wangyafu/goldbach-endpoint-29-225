import GoldbachT12.L15.Fourier
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Harmonic.Bounds

/-! On a dyadic prime block, interval restrictions separate into finitely many characters. -/

open scoped BigOperators ZMod

namespace GoldbachT12.L16

noncomputable section

variable {q : ℕ} [NeZero q]

def intervalMask (a b : ℕ) (x : ZMod q) : ℂ :=
  if x.val ∈ Finset.Ico a b then 1 else 0

def intervalCoefficient (a b : ℕ) (k : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft (intervalMask a b) k

def modeDistance (k : ZMod q) : ℕ := min k.val (q - k.val)

def modeWeight (k : ZMod q) : ℝ := 2 / (1 + (modeDistance k : ℝ))

omit [NeZero q] in
theorem modeWeight_pos (k : ZMod q) : 0 < modeWeight k := by
  unfold modeWeight
  positivity

theorem interval_fourier (a b : ℕ) (x : ZMod q) :
    intervalMask a b x = ∑ k : ZMod q, intervalCoefficient a b k * ZMod.stdAddChar (k * x) := by
  have h := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (intervalMask a b)) x
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalCoefficient, smul_eq_mul]
  ring

private theorem sum_interval_dft (a b : ℕ) (hb : b ≤ q) (k : ZMod q) :
    ZMod.dft (intervalMask a b) k = ∑ j ∈ Finset.Ico a b, ZMod.stdAddChar (-((j : ZMod q) * k)) := by
  classical
  rw [ZMod.dft_apply]
  simp only [intervalMask, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ ↦ j.val) (fun j _ ↦ (j : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [ZMod.val_natCast_of_lt ((Finset.mem_Ico.mp hj).2.trans_le hb)]⟩
  · exact fun j _ ↦ ZMod.natCast_zmod_val j
  · exact fun j hj ↦ ZMod.val_natCast_of_lt ((Finset.mem_Ico.mp hj).2.trans_le hb)
  · intro j _
    rw [ZMod.natCast_zmod_val]

private theorem char_mul_nat (j : ℕ) (k : ZMod q) :
    ZMod.stdAddChar ((j : ZMod q) * k) = phase (j : ℤ) (ZMod.toAddCircle k) := by
  rw [← ZMod.natCast_zmod_val k, ZMod.toAddCircle_natCast, ← Nat.cast_mul]
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe, phase, fourier_coe_apply]
  push_cast
  ring_nf

private theorem dirichlet_on_interval (a b : ℕ) (hb : b ≤ q) (k : ZMod q) :
    ‖ZMod.dft (intervalMask a b) k‖ = ‖L15.dirichletBlock (b - a) (-ZMod.toAddCircle k)‖ := by
  rw [sum_interval_dft a b hb, Finset.sum_Ico_eq_sum_range, L15.norm_dirichletBlock_eq]
  have h (j : ℕ) : ZMod.stdAddChar (-((j : ZMod q) * k)) = phase (j : ℤ) (-ZMod.toAddCircle k) := by
    rw [← mul_neg, char_mul_nat, map_neg]
  simp_rw [h]
  simp only [L15.dirichletPrefix, Nat.cast_add, phase_add, ← Finset.mul_sum, norm_mul, norm_phase, one_mul]

private theorem norm_zmod_torus (k : ZMod q) :
    ‖ZMod.toAddCircle k‖ = (modeDistance k : ℝ) / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : k.val < q := ZMod.val_lt k
  have hx : (k.val : ℝ) / q < 1 := (div_lt_one hq).mpr (by exact_mod_cast hv)
  have hx0 : 0 ≤ (k.val : ℝ) / q := by positivity
  rw [ZMod.toAddCircle_apply, modeDistance]
  by_cases h : k.val ≤ q - k.val
  · rw [min_eq_left h]
    apply Eq.trans ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ?_)
    · exact abs_of_nonneg hx0
    · rw [abs_of_nonneg hx0, abs_one, div_le_div_iff₀ hq (by norm_num)]
      exact_mod_cast (show k.val * 2 ≤ 1 * q by omega)
  · have h' : q - k.val ≤ k.val := le_of_not_ge h
    rw [min_eq_right h']
    have hp : (((k.val : ℝ) / q - 1 : ℝ) : Torus) = (((k.val : ℝ) / q : ℝ) : Torus) := by
      rw [AddCircle.coe_sub]
      have h1 : ((1 : ℝ) : Torus) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨(1 : ℤ), by simp⟩
      rw [h1, sub_zero]
    rw [← hp, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr]
    · rw [abs_of_nonpos (sub_nonpos.mpr hx.le), Nat.cast_sub hv.le]
      field_simp
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hx.le), abs_one]
      have ht : 1 ≤ 2 * ((k.val : ℝ) / q) := by
        rw [← mul_div_assoc, le_div_iff₀ hq]
        exact_mod_cast (show 1 * q ≤ 2 * k.val by omega)
      linarith

theorem interval_coefficient_le (a b : ℕ) (hb : b ≤ q) (k : ZMod q) :
    ‖intervalCoefficient a b k‖ ≤ modeWeight k := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hnorm : ‖intervalCoefficient a b k‖ =
      ‖L15.dirichletBlock (b - a) (-ZMod.toAddCircle k)‖ / q := by
    rw [intervalCoefficient, norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
      Real.norm_of_nonneg hq.le, dirichlet_on_interval a b hb k]
    ring
  rw [modeWeight, hnorm]
  by_cases h : modeDistance k = 0
  · simp only [h, Nat.cast_zero, add_zero, div_one]
    have hle := (L15.norm_dirichletBlock_le (b - a) (-ZMod.toAddCircle k)).trans
      (show ((b - a : ℕ) : ℝ) ≤ q by exact_mod_cast (Nat.sub_le b a).trans hb)
    exact ((div_le_one hq).2 hle).trans (by norm_num)
  · have h1 : (1 : ℝ) ≤ modeDistance k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hgeom := L15.norm_dirichletBlock_mul_norm_le (b - a) (-ZMod.toAddCircle k)
    rw [norm_neg, norm_zmod_torus] at hgeom
    rw [div_le_div_iff₀ hq (by positivity)]
    have he : ‖L15.dirichletBlock (b - a) (-ZMod.toAddCircle k)‖ * (modeDistance k : ℝ) ≤
        (q : ℝ) / 2 := by
      rw [← mul_div_assoc] at hgeom
      linarith only [(div_le_iff₀ hq).mp hgeom]
    nlinarith [mul_le_mul_of_nonneg_left h1
      (norm_nonneg (L15.dirichletBlock (b - a) (-ZMod.toAddCircle k)))]

theorem sum_zmod_eq_range {β : Type*} [AddCommMonoid β] (f : ZMod q → β) :
    (∑ k : ZMod q, f k) = ∑ j ∈ Finset.range q, f (j : ZMod q) := by
  refine Finset.sum_bij' (fun k _ ↦ k.val) (fun j _ ↦ (j : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · exact fun k _ ↦ Finset.mem_range.mpr (ZMod.val_lt k)
  · exact fun j _ ↦ Finset.mem_univ (j : ZMod q)
  · exact fun k _ ↦ ZMod.natCast_zmod_val k
  · exact fun j hj ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro k _
    rw [ZMod.natCast_zmod_val]

private theorem sum_modes_reciprocal :
    (∑ k : ZMod q, ((k.val : ℝ) + 1)⁻¹) = (harmonic q : ℝ) := by
  rw [harmonic, Rat.cast_sum, sum_zmod_eq_range]
  simp only [Rat.cast_inv, Nat.cast_add, Nat.cast_one]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

theorem sum_modeWeight_le : ∑ k : ZMod q, modeWeight k ≤ 4*(1+Real.log q) := by
  let f (k : ZMod q) : ℝ := ((k.val : ℝ) + 1)⁻¹
  have hdist (k : ZMod q) : modeDistance k = min k.val (-k).val := by
    by_cases h : k = 0
    · simp [modeDistance, h]
    · have : NeZero k := ⟨h⟩
      rw [ZMod.val_neg_of_ne_zero, modeDistance]
  have hneg : (∑ k : ZMod q, f (-k)) = ∑ k : ZMod q, f k :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ ↦ rfl)
  calc
    _ ≤ ∑ k : ZMod q, 2*(f k + f (-k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hf (j : ZMod q) : 0 ≤ f j := by unfold f; positivity
      rw [modeWeight, hdist]
      by_cases hk : k.val ≤ (-k).val
      · rw [min_eq_left hk, div_eq_mul_inv, add_comm (1 : ℝ)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf (-k))) (by norm_num)
      · rw [min_eq_right (le_of_not_ge hk), div_eq_mul_inv, add_comm (1 : ℝ)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hf k)) (by norm_num)
    _ = 4 * (harmonic q : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hneg, show ∑ k : ZMod q, f k = _ from sum_modes_reciprocal]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by norm_num)

#print axioms interval_fourier
#print axioms interval_coefficient_le
#print axioms sum_modeWeight_le

end
end GoldbachT12.L16
