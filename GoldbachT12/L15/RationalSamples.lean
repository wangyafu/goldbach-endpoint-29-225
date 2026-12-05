import GoldbachT12.L15.PrimeCharge

/-! Complete numerator samples at a common offset, used to bound the Farey envelope. -/

open scoped BigOperators ComplexConjugate

namespace GoldbachT12
namespace L15

noncomputable section

def rationalPoint (b : ℤ) (q : ℕ) : Torus := ((b : ℝ) / (q : ℝ) : ℝ)

theorem phase_add_arg (h : ℤ) (x y : Torus) : phase h (x + y) = phase h x * phase h y := by
  simp only [phase, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem phase_nsmul_arg (h : ℤ) (q : ℕ) (α : Torus) : phase h (q • α) = phase h α ^ q := by
  induction q with
  | zero => simp [phase]
  | succ q ih => rw [succ_nsmul, phase_add_arg, ih, pow_succ]

private theorem nsmul_reciprocal (b : ℕ) (q : ℕ) : b • rationalPoint 1 q = rationalPoint b q := by
  unfold rationalPoint
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  push_cast
  congr 1
  ring

theorem complete_rational_character {q : ℕ} (hq : 0 < q) (h : ℤ) :
    ∑ b ∈ Finset.range q, phase h (rationalPoint b q) = if (q : ℤ) ∣ h then (q : ℂ) else 0 := by
  let α := rationalPoint 1 q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx : h • α = rationalPoint h q := by
    unfold α rationalPoint
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    push_cast
    congr 1
    ring
  have hz : phase h α = 1 ↔ (q : ℤ) ∣ h := by
    have hu : phase h α = 1 ↔ h • α = 0 := by
      rw [phase, fourier_apply]
      have h1 : ((AddCircle.toCircle (0 : Torus) : Circle) : ℂ) = 1 := by simp
      rw [← h1]
      exact Subtype.coe_injective.eq_iff.trans ((AddCircle.injective_toCircle one_ne_zero).eq_iff)
    rw [hu, hx, rationalPoint, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul, mul_one, eq_div_iff hq'] at hk
      refine ⟨k, ?_⟩
      exact_mod_cast hk.symm.trans (mul_comm _ _)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      push_cast
      rw [mul_comm, mul_div_cancel_right₀ _ hq']
  have hp : phase h α ^ q = 1 := by
    rw [← phase_nsmul_arg, show q • α = rationalPoint q q from nsmul_reciprocal q q, rationalPoint]
    push_cast
    rw [div_self hq', AddCircle.coe_period]
    simp [phase]
  simp only [← nsmul_reciprocal, ← show α = rationalPoint 1 q by rfl, phase_nsmul_arg]
  by_cases hd : (q : ℤ) ∣ h
  · simp [hz.mpr hd, hd, Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hd]
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt hz.mp hd))
    rw [geom_sum_mul, hp, sub_self, zero_mul]

private def sampleWeight (Q : ℕ) (h : ℤ) : ℝ :=
  ∑ q ∈ Finset.Ico Q (2 * Q), if (q : ℤ) ∣ h then (q : ℝ) else 0

private theorem sampleWeight_nonneg (Q : ℕ) (h : ℤ) : 0 ≤ sampleWeight Q h := by
  unfold sampleWeight
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

private theorem sampleWeight_zero (Q : ℕ) : sampleWeight Q 0 ≤ 2 * (Q : ℝ)^2 := calc
  _ ≤ ∑ _q ∈ Finset.Ico Q (2 * Q), (2 * (Q : ℝ)) := by
    unfold sampleWeight
    refine Finset.sum_le_sum fun q hq ↦ ?_
    simpa using (show (q : ℝ) ≤ 2 * Q by exact_mod_cast (Finset.mem_Ico.mp hq).2.le)
  _ = _ := by
    simp only [Finset.sum_const, Nat.card_Ico, show 2 * Q - Q = Q by omega, nsmul_eq_mul]
    ring

private theorem sampleWeight_ne_zero (Q : ℕ) {h : ℤ} (hh : h ≠ 0) {D : ℝ}
    (hD : (h.natAbs.divisors.card : ℝ) ≤ D) : sampleWeight Q h ≤ 2 * Q * D := by
  classical
  let I := Finset.Ico Q (2 * Q)
  let J := I.filter fun q : ℕ ↦ (q : ℤ) ∣ h
  have hJ : J ⊆ h.natAbs.divisors := fun q hq ↦ Nat.mem_divisors.mpr
    ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hq).2, Int.natAbs_ne_zero.mpr hh⟩
  have hc : (J.card : ℝ) ≤ D := (by exact_mod_cast Finset.card_le_card hJ :
    (J.card : ℝ) ≤ (h.natAbs.divisors.card : ℝ)).trans hD
  unfold sampleWeight
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _q ∈ J, (2 * (Q : ℝ)) := Finset.sum_le_sum fun q hq ↦ by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2.le
    _ = (2 * (Q : ℝ)) * J.card := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- The shared-offset square mean over a denominator block, with the diagonal separated. -/
theorem rational_samples_square_le (p : ProbabilityWeight) {Q : ℕ} (hQ : 0 < Q) (β : Torus) {D : ℝ}
    (hD : 0 ≤ D) (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D) :
    ∑ q ∈ Finset.Ico Q (2 * Q), ∑ b ∈ Finset.range q, ‖p.fourier (rationalPoint b q + β)‖^2 ≤
      2 * (Q : ℝ)^2 * p.squareMass + 2 * Q * D := by
  classical
  let I := Finset.Ico Q (2 * Q)
  let A := p.coeff.support
  let w : ℤ → ℝ := p.coeff
  let c (x y : ℤ) : ℂ := (w x : ℂ) * (w y : ℂ) * phase (x - y) β
  let lhs : ℝ := ∑ q ∈ I, ∑ b ∈ Finset.range q, ‖p.fourier (rationalPoint b q + β)‖^2
  have hterm (q b : ℕ) : (‖p.fourier (rationalPoint b q + β)‖^2 : ℝ) =
      (∑ x ∈ A, ∑ y ∈ A, c x y * phase (x - y) (rationalPoint b q)).re := by
    have hc := norm_sum_phase_sq A (fun x ↦ (w x : ℂ)) id (rationalPoint b q + β)
    simp only [id_eq, Complex.conj_ofReal] at hc
    have h0 := congrArg Complex.re hc
    rw [Complex.ofReal_re] at h0
    change ‖p.fourier (rationalPoint b q + β)‖^2 = _ at h0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [phase_add_arg]
    dsimp only [c]
    ring
  have hlhs : lhs = (∑ x ∈ A, ∑ y ∈ A, c x y * (sampleWeight Q (x - y) : ℂ)).re := calc
    _ = (∑ q ∈ I, ∑ b ∈ Finset.range q, ∑ x ∈ A, ∑ y ∈ A,
        c x y * phase (x - y) (rationalPoint b q)).re := by
      simp only [lhs, hterm, Complex.re_sum]
    _ = (∑ q ∈ I, ∑ x ∈ A, ∑ y ∈ A, c x y * (if (q : ℤ) ∣ x-y then (q : ℂ) else 0)).re := by
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := hQ.trans_le (Finset.mem_Ico.mp hq).1
      simp only [Finset.sum_comm (s := Finset.range q) (t := A), ← Finset.mul_sum,
        complete_rational_character hq']
    _ = _ := by
      congr 1
      simp only [sampleWeight, Complex.ofReal_sum, ← Finset.mul_sum,
        Finset.sum_comm (s := I) (t := A), Complex.ofReal_natCast, apply_ite Complex.ofReal,
        Complex.ofReal_zero, I]
  have hw (x : ℤ) : 0 ≤ w x := p.nonneg x
  have hsplit (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) :
     (c x y * (sampleWeight Q (x - y) : ℂ)).re ≤
        (if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) + w x * w y * (2 * Q * D) := by
    by_cases hxy : x = y
    · subst y
      simp only [c, sub_self, phase_zero, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, if_true]
      have h₁ := mul_le_mul_of_nonneg_left (sampleWeight_zero Q) (mul_nonneg (hw x) (hw x))
      have h₂ : 0 ≤ w x * w x * (2 * Q * D) :=
        mul_nonneg (mul_nonneg (hw x) (hw x)) (by positivity)
      simpa only [pow_two] using h₁.trans (le_add_of_nonneg_right h₂)
    · have h₁ : ‖c x y * (sampleWeight Q (x - y) : ℂ)‖ ≤ w x * w y * (2 * Q * D) := by
        simp only [c, norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hw x), Real.norm_of_nonneg (hw y),
          Real.norm_of_nonneg (sampleWeight_nonneg ..)]
        exact mul_le_mul_of_nonneg_left (sampleWeight_ne_zero Q (sub_ne_zero.mpr hxy) (hdiv x hx y hy hxy))
          (mul_nonneg (p.nonneg x) (p.nonneg y))
      simpa only [if_neg hxy, zero_add] using (Complex.re_le_norm _).trans h₁
  change lhs ≤ _
  rw [hlhs, Complex.re_sum]
  simp only [Complex.re_sum]
  refine (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hsplit x y hx hy).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have hdiag (x : ℤ) (hx : x ∈ A) :
      (∑ y ∈ A, if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) = w x^2 * (2 * (Q : ℝ)^2) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h hx).elim
  have hc : ∑ x ∈ A, (∑ y ∈ A, if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) =
      p.squareMass * (2 * (Q : ℝ)^2) := by
    change _ = (∑ x ∈ A, w x^2) * (2 * (Q : ℝ)^2)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hdiag
  rw [hc]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, A, w, p.mass_one, one_mul]
  ring

#print axioms complete_rational_character
#print axioms rational_samples_square_le

end
end L15
end GoldbachT12
