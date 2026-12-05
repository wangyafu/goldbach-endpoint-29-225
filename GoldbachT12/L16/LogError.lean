import GoldbachT12.L16.BranchErrors

/-! Uniform logarithmic savings after the two errors are combined. -/

open scoped BigOperators
open MeasureTheory Filter

namespace GoldbachT12.L16.RoughPrimeBranch

noncomputable section

theorem truncation_log_bound (d b : ℕ) (hb : 0 < b) {D B A : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (_hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) {L z Z : ℝ}, 0 < X → Real.exp 1 ≤ L → 1 + Real.log X ≤ L →
      2 ≤ z → z ≤ L^D → ∀ r : RoughPrimeBranch d b, ‖r.scale‖ ≤ A*L →
      (∫ α : Torus, ‖finiteTransform X (r.truncationError z Z ⌈C*Real.log L⌉₊) α‖^2 ∂haar) ≤
        (A*((2:ℝ)^b-1))^2 * X * L^(-B) := by
  let G : ℕ := 2^(4*d)-1
  let H : ℝ := 2*B+4+G
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨C,hC,hcut⟩ := sieveError_log_cutoff (a := 4*b) (by omega) hD hH
  refine ⟨C,hC,fun X L z Z hX hL hLX hz hzL r hs ↦ ?_⟩
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have hbase : 0 ≤ 1+Real.log (X:ℝ) := by
    linarith [Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)]
  have h₂ : 0 ≤ (2:ℝ)^b-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs' : (‖r.scale‖ * ((2:ℝ)^b-1))^2 ≤ (A*L*((2:ℝ)^b-1))^2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h₂) (mul_le_mul_of_nonneg_right hs h₂) _
  have hroot : Real.sqrt ((X:ℝ)*L^G) * Real.sqrt ((X:ℝ)*L^(-H)) = (X:ℝ)*L^(-B-2) := by
    rw [← Real.sqrt_mul (show 0 ≤ (X:ℝ)*L^G by positivity),
      show (X:ℝ)*L^G*((X:ℝ)*L^(-H)) = (X:ℝ)^2*(L^G * L^(-H)) by ring,
      ← Real.rpow_natCast L G, ← Real.rpow_add hL0, Real.sqrt_mul (sq_nonneg (X:ℝ)),
      Real.sqrt_sq (Nat.cast_nonneg X), Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    congr 2
    dsimp [H]
    ring
  refine (r.truncation_fourier_moment X _ hX z Z).trans ?_
  change (‖r.scale‖ * ((2:ℝ)^b-1))^2 * Real.sqrt ((X:ℝ)*(1+Real.log X)^G) *
    Real.sqrt (∑ n ∈ Finset.Ioc 0 X, (sieveErrorMajorant z ⌈C*Real.log L⌉₊ n : ℝ)^(4*b)) ≤ _
  calc
    _ ≤ (A*L*((2:ℝ)^b-1))^2 * Real.sqrt ((X:ℝ)*L^G) * Real.sqrt ((X:ℝ)*L^(-H)) := by
      exact mul_le_mul (mul_le_mul hs' (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbase hLX _) (Nat.cast_nonneg _))) (Real.sqrt_nonneg _) (sq_nonneg _))
        (Real.sqrt_le_sqrt (hcut X hL hz hzL)) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, hroot, show (A*L*((2:ℝ)^b-1))^2 * ((X:ℝ)*L^(-B-2)) =
        (A*((2:ℝ)^b-1))^2 * X * (L^2*L^(-B-2)) by ring,
        ← Real.rpow_natCast L 2, Nat.cast_ofNat, ← Real.rpow_add hL0, show 2 + (-B-2) = -B by ring]

theorem squarefree_log_bound (d b : ℕ) {t B A : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ (Z : ℕ) (r : RoughPrimeBranch d b),
      (2*(X:ℝ))^t ≤ Z → ‖r.scale‖ ≤ A*logScale X →
      (∫ α : Torus, ‖finiteTransform X (r.squarefreeError Z) α‖^2 ∂haar) ≤ C * X * logScale X^(-B) := by
  let e : ℝ := t/(4*((d:ℝ)+1))
  have he : 0 < e := by positivity
  obtain ⟨D,hD,hdiv⟩ := L15.divisor_count_subpower e he
  refine ⟨2*(A*D^d)^2,by positivity,?_⟩
  have hXpow : ∀ᶠ X : ℕ in atTop, 2 ≤ (X:ℝ)^t :=
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1:ℕ),hXpow,
    logScale_power_bound (r := B+2) (e := t/2) (η := 1) (by linarith) (by positivity) (by norm_num)] with X hX hpow hlog
  intro Z r hZ hs
  let L := logScale X
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0:ℝ) < X := zero_lt_one.trans_le hX1
  have hXt : (X:ℝ)^t ≤ Z := (Real.rpow_le_rpow hp.le (by linarith) ht.le).trans hZ
  have hZn : 2 ≤ Z := by exact_mod_cast hpow.trans hXt
  have hXp : (X:ℝ)^t / 2 ≤ (Z:ℝ) - 1 := by linarith
  have hL := zero_lt_one.trans_le (logScale_one_le hX)
  let U := (A*D^d)*L*(X:ℝ)^(t/4)
  have hU : 0 ≤ U := by positivity
  have hc (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) : ‖r.scale‖ * (n.divisors.card : ℝ)^d ≤ U := by
    have hn' := Finset.mem_Ioc.mp hn
    have hexp : e * (d:ℝ) ≤ t/4 := by
      dsimp [e]
      have hd : (0:ℝ) ≤ d := by positivity
      have hden : (0:ℝ) < 4*((d:ℝ)+1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    have hbase := (hdiv n hn'.1.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (n:ℝ) ≤ X by exact_mod_cast hn'.2) he.le) hD.le)
    calc
      _ ≤ A*L*(D*(X:ℝ)^e)^d := mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _)
        (by positivity) (by positivity)
      _ = A*L*D^d*(X:ℝ)^(e*(d:ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((X:ℝ)^e) d, ← Real.rpow_mul hp.le]; ring
      _ ≤ U := by
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
          (show 0 ≤ A*L*D^d by positivity)).trans_eq ?_
        change A*L*D^d*(X:ℝ)^(t/4) = (A*D^d)*L*(X:ℝ)^(t/4)
        ring
  have hden : 0 < (X:ℝ)^t/2 := by positivity
  have hterm : (X:ℝ) / ((Z:ℝ)-1) ≤ (X:ℝ) / ((X:ℝ)^t/2) :=
    div_le_div_of_nonneg_left hp.le hden hXp
  have hpay : L^2 * (X:ℝ)^(-(t/2)) ≤ L^(-B) := by
    have h₁ : L^(B+2) ≤ (X:ℝ)^(t/2) := by simpa only [one_mul] using hlog
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (X:ℝ)^(-(t/2)) by positivity)
    rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero] at h₂
    calc
      _ = L^(-B) * (L^(B+2) * (X:ℝ)^(-(t/2))) := by
        rw [← mul_assoc, ← Real.rpow_add hL, show -B+(B+2)=2 by ring, Real.rpow_ofNat]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h₂ (show 0 ≤ L^(-B) by positivity)
  refine (r.squarefree_fourier_moment X Z hZn U hc).trans ((mul_le_mul_of_nonneg_right hterm (sq_nonneg _)).trans ?_)
  calc
    _ = 2*(A*D^d)^2 * X * (L^2*(X:ℝ)^(-(t/2))) := by
      have heq : ((X:ℝ)^(t/4))^2 * ((X:ℝ)^t)⁻¹ = (X:ℝ)^(-(t/2)) := by
        rw [← Real.rpow_ofNat, ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
        congr 1
        ring
      dsimp only [U]
      rw [div_div_eq_mul_div, div_eq_mul_inv]
      linear_combination (norm := ring) (2*(A*D^d)^2 * X * L^2) * heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay (by positivity)

#print axioms truncation_log_bound
#print axioms squarefree_log_bound

end
end GoldbachT12.L16.RoughPrimeBranch
