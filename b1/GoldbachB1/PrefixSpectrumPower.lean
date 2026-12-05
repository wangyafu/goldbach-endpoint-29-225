import GoldbachB1.PrefixSpectrumScale

/-! Retain a strict power saving after returning a frozen-prefix box to scale `X`. -/

open Filter

namespace GoldbachT12.B1

theorem prefixScale_cover {X m : ℕ} (hX : 0 < X) (hm : 0 < m) : X ≤ m * prefixScale X m := by
  have h := Nat.mod_add_div (X - 1) m
  have hrem := Nat.mod_lt (X - 1) hm
  simp only [prefixScale, Nat.mul_add, Nat.mul_one]
  omega

theorem prefixScale_product_le (X m : ℕ) : m * prefixScale X m ≤ X + m := by
  rw [prefixScale, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm m ((X - 1) / m)]
  exact Nat.add_le_add_right ((Nat.div_mul_le_self (X - 1) m).trans (Nat.sub_le X 1)) m

theorem eventually_prefixScale_atTop {r : ℝ} (hr : r < 1) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ r → N ≤ prefixScale X m := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (N : ℝ), eventually_ge_atTop (1 : ℕ)] with X hN hX
  intro m hm hmr
  exact Nat.cast_le.mp (hN.trans (prefixScale_bounds hX hm hmr).2.2)

theorem prefixScale_restore_saving {X m : ℕ} {r δ : ℝ} (hX : 0 < X) (hm : 0 < m)
    (hr : r ≤ 1) (hδ : 0 ≤ δ) (hmr : (m : ℝ) ≤ (X : ℝ) ^ r) :
    (m : ℝ) * (prefixScale X m : ℝ) ^ (1 - δ) ≤ 2 * (X : ℝ) ^ (1 - δ * (1 - r)) := by
  let Y := prefixScale X m
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hx1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hmX : (m : ℝ) ≤ X := hmr.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hr).trans_eq (Real.rpow_one _))
  have hmy : (m : ℝ) * Y ≤ 2 * (X : ℝ) := by
    have h : (m : ℝ) * Y ≤ (X : ℝ) + m := by exact_mod_cast prefixScale_product_le X m
    linarith only [h, hmX]
  have htail : (Y : ℝ) ^ (-δ) ≤ (X : ℝ) ^ (-δ * (1 - r)) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 - r)) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) (prefixScale_bounds hX hm hmr).2.2 (neg_nonpos.mpr hδ)
      _ = _ := by rw [← Real.rpow_mul hx.le, mul_comm]
  rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one, ← mul_assoc]
  refine (mul_le_mul hmy htail (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc]
  congr 1
  calc
    _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-δ * (1 - r)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- A fixed dyadic constant still fits the short-prime wall at the prefix scale. -/
theorem eventually_prefixScale_short {r u v C : ℝ} (hv : 0 ≤ v) (hroom : u < (1 - r) * v) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (X : ℝ) ^ r →
      C * (X : ℝ) ^ u ≤ (prefixScale X m : ℝ) ^ v := by
  let δ := (1 - r) * v - u
  have hδ : 0 < δ := sub_pos.mpr hroom
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)] with X hC hX
  intro m hm hmr
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  calc
    _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ u := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ((X : ℝ) ^ (1 - r)) ^ v := by rw [← Real.rpow_add hx, ← Real.rpow_mul hx.le, sub_add_cancel]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (prefixScale_bounds hX hm hmr).2.2 hv

/-- The DS6 sharp cuts start above `X/4`. At the frozen-prefix scale their
product intervals therefore satisfy the `FixedBox` lower bound `Y/8`. -/
theorem prefixScale_product_interval {X m : ℕ} (hX : 0 < X) (hm : 0 < m) (hmX : m ≤ X)
    {lo hi : ℝ} (hlo : (X : ℝ) / 4 ≤ lo) (hhi : hi ≤ 2 * (X : ℝ)) :
    (prefixScale X m : ℝ) / 8 ≤ lo / m ∧ hi / m ≤ 2 * (prefixScale X m : ℝ) := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmX' : (m : ℝ) ≤ X := Nat.cast_le.mpr hmX
  have hcover : (X : ℝ) ≤ (m : ℝ) * (prefixScale X m : ℝ) := by
    exact_mod_cast prefixScale_cover hX hm
  have hsize : (m : ℝ) * (prefixScale X m : ℝ) ≤ (X : ℝ) + m := by
    exact_mod_cast prefixScale_product_le X m
  refine ⟨(le_div_iff₀ hm₀).mpr ?_, (div_le_iff₀ hm₀).mpr ?_⟩ <;> linarith only [hlo, hhi, hcover, hsize, hmX']

#print axioms prefixScale_product_le
#print axioms eventually_prefixScale_atTop
#print axioms prefixScale_restore_saving
#print axioms eventually_prefixScale_short
#print axioms prefixScale_product_interval

end GoldbachT12.B1
