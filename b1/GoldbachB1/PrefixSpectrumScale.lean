import GoldbachB1.FareyHeightAlignment

/-! Scale and probability-mass budgets for the L11 transfer after a frozen prefix. -/

open Filter

namespace GoldbachT12.B1

noncomputable section

/-- Least positive scale whose product with `m` covers a positive `X`. -/
def prefixScale (X m : ℕ) : ℕ := (X - 1) / m + 1

theorem prefixScale_bounds {X m : ℕ} (hX : 0 < X) (hm : 0 < m) {r : ℝ}
    (hmr : (m : ℝ) ≤ (X : ℝ) ^ r) :
    X ≤ m * prefixScale X m ∧ prefixScale X m ≤ X ∧ (X : ℝ) ^ (1 - r) ≤ prefixScale X m := by
  let Y := prefixScale X m
  have hcover : X ≤ m * Y := by
    have h := Nat.mod_add_div (X - 1) m
    have hrem := Nat.mod_lt (X - 1) hm
    simp only [Y, prefixScale, Nat.mul_add, Nat.mul_one]
    omega
  have hle : Y ≤ X := by
    have h := Nat.div_le_self (X - 1) m
    dsimp only [Y, prefixScale]
    omega
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hy : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  refine ⟨hcover, hle, ?_⟩
  rw [Real.rpow_sub hx, Real.rpow_one]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
  exact (show (X : ℝ) ≤ (m : ℝ) * (Y : ℝ) by exact_mod_cast hcover).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmr hy)

theorem eventually_prefixSpectrum_mass {r a t : ℝ} (ha : 0 ≤ a) (hgap : a + 2 * r < t) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ r →
      ∀ η M : ℝ, 0 < η → M ≤ (X : ℝ) ^ (-t) * η ^ 2 →
        (4 * (m : ℝ) / η) ^ 2 * M ≤ (prefixScale X m : ℝ) ^ (-a) := by
  let ε := t - (a + 2 * r)
  have he : 0 < ε := sub_pos.mpr hgap
  have hε := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hε.eventually_ge_atTop 16, eventually_ge_atTop (1 : ℕ)] with X h16 hX
  intro m hm hmr η M hη hM
  let Y := prefixScale X m
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hy : (0 : ℝ) < Y := by unfold Y prefixScale; positivity
  have hXY : (Y : ℝ) ≤ X := Nat.cast_le.mpr (prefixScale_bounds (by omega) hm hmr).2.1
  have hm₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hmr 2
  calc
    _ ≤ (4 * (m : ℝ) / η) ^ 2 * ((X : ℝ) ^ (-t) * η ^ 2) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = 16 * (m : ℝ) ^ 2 * (X : ℝ) ^ (-t) := by field_simp; ring
    _ ≤ 16 * ((X : ℝ) ^ r) ^ 2 * (X : ℝ) ^ (-t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm₂ (by norm_num)) (Real.rpow_nonneg hx.le _)
    _ = 16 * (X : ℝ) ^ (2 * r - t) := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring
    _ ≤ (X : ℝ) ^ ε * (X : ℝ) ^ (2 * r - t) :=
      mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hx.le _)
    _ = (X : ℝ) ^ (-a) := by rw [← Real.rpow_add hx]; congr 1; dsimp only [ε]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hy hXY (neg_nonpos.mpr ha)

theorem eventually_prefixSpectrum_height {r ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 2)
    (hgap : r + ρ' < ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ r →
      (m : ℝ) * (prefixScale X m : ℝ) ^ ρ' < (X : ℝ) ^ ρ ∧
      2 * ((m : ℝ) * (prefixScale X m : ℝ) ^ ρ') < (Nat.sqrt X : ℝ) := by
  filter_upwards [eventually_farey_heightMargin hρ hρ₁] with X hX
  intro m hm hmr
  have hx : (1 : ℝ) < X := Nat.one_lt_cast.mpr (by omega)
  have hXY : (prefixScale X m : ℝ) ≤ X := Nat.cast_le.mpr (prefixScale_bounds (by omega) hm hmr).2.1
  have hlt : (m : ℝ) * (prefixScale X m : ℝ) ^ ρ' < (X : ℝ) ^ ρ := calc
    _ ≤ (X : ℝ) ^ r * (X : ℝ) ^ ρ' := mul_le_mul hmr
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hXY hρ') (by positivity) (by positivity)
    _ = (X : ℝ) ^ (r + ρ') := (Real.rpow_add (zero_lt_one.trans hx) _ _).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx hgap
  exact ⟨hlt, (mul_lt_mul_of_pos_left hlt (by norm_num)).trans hX.2.2⟩

#print axioms prefixScale_bounds
#print axioms eventually_prefixSpectrum_mass
#print axioms eventually_prefixSpectrum_height

end

end GoldbachT12.B1
