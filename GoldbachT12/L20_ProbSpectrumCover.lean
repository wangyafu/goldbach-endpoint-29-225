import GoldbachT12.LogScale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! L20: geometric rounding, removal of small level sets and the integral consequence. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory

namespace GoldbachT12

noncomputable section

private def threshold (ε u : ℝ) (j : ℕ) : ℝ := ε * u ^ j

private def increment (ε u : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => ε
  | j + 1 => threshold ε u (j + 1) - threshold ε u j

private theorem threshold_mono {ε u : ℝ} (hε : 0 ≤ ε) (hu : 1 ≤ u) :
    Monotone (threshold ε u) := fun _ _ h ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu h) hε

private theorem increment_nonneg {ε u : ℝ} (hε : 0 ≤ ε) (hu : 1 ≤ u) (j : ℕ) :
    0 ≤ increment ε u j := by
  cases j with
  | zero => exact hε
  | succ j => exact sub_nonneg.mpr (threshold_mono hε hu (Nat.le_succ j))

private def rounded (ε u : ℝ) (J : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, if threshold ε u j ≤ w then increment ε u j else 0

private theorem rounded_le {ε u w : ℝ} (hε : 0 ≤ ε) (hu : 1 ≤ u) (hw : 0 ≤ w) (J : ℕ) :
    rounded ε u J w ≤ w := by
  have h : ∀ J : ℕ, if threshold ε u J ≤ w then
      rounded ε u (J + 1) w = threshold ε u J else rounded ε u (J + 1) w ≤ w := by
    intro J
    induction J with
    | zero =>
      by_cases h : ε ≤ w <;> simp [rounded, threshold, increment, h, hw]
    | succ J ih =>
      by_cases hj : threshold ε u (J + 1) ≤ w
      · have hprev := (threshold_mono hε hu (Nat.le_succ J)).trans hj
        simp only [if_pos hprev] at ih
        rw [if_pos hj, rounded, Finset.sum_range_succ, if_pos hj, ← rounded, ih, increment]
        ring
      · rw [if_neg hj, rounded, Finset.sum_range_succ, if_neg hj, add_zero, ← rounded]
        split at ih
        next hprev => rw [ih]; exact hprev
        next => exact ih
  cases J with
  | zero => simpa [rounded] using hw
  | succ J =>
    specialize h J
    split at h
    next hJ => rw [h]; exact hJ
    next => exact h

private theorem rounded_error {ε u w : ℝ} (hε : 0 ≤ ε) (hu : 1 ≤ u) (hw : 0 ≤ w)
    {J : ℕ} (hJ : w < threshold ε u J) :
    w - rounded ε u J w ≤ ε + (u - 1) * w := by
  induction J with
  | zero =>
    simp only [threshold, pow_zero, mul_one] at hJ
    simp only [rounded, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact hJ.le.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hw))
  | succ J ih =>
    by_cases hj : threshold ε u J ≤ w
    · have heq : rounded ε u (J + 1) w = threshold ε u J := by
        have hfull : ∀ j < J + 1, threshold ε u j ≤ w :=
          fun j hj' ↦ (threshold_mono hε hu (by omega)).trans hj
        have htel : ∀ j : ℕ,
            ∑ i ∈ Finset.range (j + 1), increment ε u i = threshold ε u j := by
          intro j
          induction j with
          | zero => simp [increment, threshold]
          | succ j ih' => rw [Finset.sum_range_succ, ih', increment]; ring
        unfold rounded
        rw [← htel J]
        exact Finset.sum_congr rfl (fun i hi ↦ if_pos (hfull i (Finset.mem_range.mp hi)))
      rw [heq]
      have hmul : (u - 1) * threshold ε u J ≤ (u - 1) * w :=
        mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hu)
      rw [show threshold ε u (J + 1) = u * threshold ε u J by
        simp only [threshold, pow_succ]; ring] at hJ
      linarith
    · rw [rounded, Finset.sum_range_succ, if_neg hj, add_zero, ← rounded]
      exact ih (lt_of_not_ge hj)

private theorem coeff_le_one (p : ProbabilityWeight) (n : ℤ) (hn : n ∈ p.coeff.support) :
    p.coeff n ≤ 1 := p.mass_one ▸ Finset.single_le_sum (fun i _ ↦ p.nonneg i) hn

private def level (s : Finset ℤ) (w : ℤ → ℝ) (b : ℤ → ℕ) (ε u : ℝ)
    (i : ℕ × ℕ) : Finset ℤ :=
  s.filter (fun n ↦ b n = i.1 ∧ threshold ε u i.2 ≤ w n)

private theorem level_antitone (s : Finset ℤ) (w : ℤ → ℝ) (b : ℤ → ℕ) {ε u : ℝ}
    (hε : 0 ≤ ε) (hu : 1 ≤ u) (k : ℕ) : Antitone (fun j ↦ level s w b ε u (k, j)) := by
  intro i j hij n hn
  simp only [level, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, (threshold_mono hε hu hij).trans hn.2.2⟩

private theorem filter_mem_eq {s B : Finset ℤ} (h : B ⊆ s) : s.filter (· ∈ B) = B := by
  ext n
  rw [Finset.mem_filter]
  exact ⟨And.right, fun hn ↦ ⟨h hn, hn⟩⟩

private theorem fourier_of_layers {ι : Type*} (s : Finset ℤ) (I : Finset ι)
    (A : ι → Finset ℤ) (d : ι → ℝ) (hA : ∀ i ∈ I, A i ⊆ s) (α : Torus) :
    fourierSum s (fun n ↦ ∑ i ∈ I, if n ∈ A i then d i else 0) α =
      ∑ i ∈ I, (d i : ℂ) * setFourier (A i) α := by
  classical
  unfold fourierSum setFourier
  calc
    _ = ∑ n ∈ s, ∑ i ∈ I, if n ∈ A i then (d i : ℂ) * phase n α else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split <;> simp_all
    _ = ∑ i ∈ I, ∑ n ∈ s, if n ∈ A i then (d i : ℂ) * phase n α else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum, filter_mem_eq (hA i hi)]

private theorem norm_fourier_le (s : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n)
    (α : Torus) : ‖fourierSum s f α‖ ≤ ∑ n ∈ s, f n := by
  unfold fourierSum
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf n hn)]

private theorem norm_fourier_sub_le (s : Finset ℤ) (w v : ℤ → ℝ)
    (hv : ∀ n ∈ s, v n ≤ w n) (α : Torus) :
    ‖fourierSum s w α - fourierSum s v α‖ ≤ ∑ n ∈ s, (w n - v n) := by
  have h : fourierSum s w α - fourierSum s v α = fourierSum s (fun n ↦ w n - v n) α := by
    simp only [fourierSum, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
  rw [h]
  exact norm_fourier_le s _ (fun n hn ↦ sub_nonneg.mpr (hv n hn)) α

private theorem sum_on_small_set (p : ProbabilityWeight) (B : Finset ℤ)
    (hB : B ⊆ p.coeff.support) {K m σ : ℝ} (hc : (B.card : ℝ) ≤ K * m)
    (hm : K * m * p.squareMass ≤ (σ / 8)^2) (hσ : 0 ≤ σ) :
    ∑ n ∈ B, p.coeff n ≤ σ / 8 := by
  have hsq : (∑ n ∈ B, p.coeff n)^2 ≤ (B.card : ℝ) * ∑ n ∈ B, (p.coeff n)^2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun n ↦ p.coeff n))
  have hsq' : (∑ n ∈ B, p.coeff n)^2 ≤ (σ / 8)^2 :=
    hsq.trans ((mul_le_mul hc (Finset.sum_le_sum_of_subset_of_nonneg hB
      (fun n _ _ ↦ sq_nonneg (p.coeff n))) (Finset.sum_nonneg (fun n _ ↦ sq_nonneg (p.coeff n)))
      ((Nat.cast_nonneg B.card).trans hc)).trans hm)
  exact le_of_sq_le_sq hsq' (by positivity)

/-- The finite covering estimate before choosing the block and threshold counts. -/
private theorem finite_cover (p : ProbabilityWeight) {σ ε m : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hm : 0 ≤ m) (K J : ℕ) (b : ℤ → ℕ) (hb : ∀ n ∈ p.coeff.support, b n < K)
    (hJ : 1 < threshold ε (1 + σ / 16) J)
    (hcut : (p.coeff.support.card : ℝ) * ε ≤ σ / 16)
    (hsmall : (K : ℝ) * m * p.squareMass ≤ (σ / 8)^2) :
    ∃ A : Finset (Finset ℤ), A.card ≤ K * J ∧
      (∀ a ∈ A, m ≤ (a.card : ℝ) ∧ a ⊆ p.coeff.support ∧ ∃ k < K, ∀ n ∈ a, b n = k) ∧
      S p σ ⊆ ⋃ a ∈ A, setSpectrum a (σ / 2) := by
  classical
  let s := p.coeff.support
  let w : ℤ → ℝ := p.coeff
  let u : ℝ := 1 + σ / 16
  have hu : 1 ≤ u := by dsimp [u]; linarith
  let A := level s w b ε u
  let d (i : ℕ × ℕ) := increment ε u i.2
  let I := (Finset.range K).product (Finset.range J)
  let good := I.filter (fun i ↦ m ≤ (A i).card)
  let bad (k : ℕ) := (Finset.range J).filter (fun j ↦ ((A (k, j)).card : ℝ) < m)
  let B (k : ℕ) : Finset ℤ := if h : (bad k).Nonempty then A (k, (bad k).min' h) else ∅
  let small := (Finset.range K).biUnion B
  have hAs (i : ℕ × ℕ) : A i ⊆ s := Finset.filter_subset _ _
  have hBad {k j : ℕ} (hk : k < K) (hj : j ∈ bad k) : A (k, j) ⊆ small := by
    intro n hn
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    have h : (bad k).Nonempty := ⟨j, hj⟩
    dsimp [B]
    rw [dif_pos h]
    exact level_antitone s w b hε hu k (Finset.min'_le _ _ hj) hn
  have hBs (k : ℕ) : B k ⊆ s := by
    dsimp [B]
    split
    · exact hAs _
    · exact Finset.empty_subset _
  have hBc (k : ℕ) : ((B k).card : ℝ) ≤ m := by
    dsimp [B]
    split
    next h => exact (Finset.mem_filter.mp (Finset.min'_mem (bad k) h)).2.le
    next => simpa using hm
  have hsmallCard : (small.card : ℝ) ≤ (K : ℝ) * m := calc
    (small.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((B k).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range K) (t := B))
    _ ≤ ∑ _k ∈ Finset.range K, m := Finset.sum_le_sum fun k _ ↦ hBc k
    _ = _ := by simp
  have hsmallSub : small ⊆ s := fun n hn ↦ by
    obtain ⟨k, _, hn⟩ := Finset.mem_biUnion.mp hn
    exact hBs k hn
  let v (n : ℤ) := ∑ i ∈ good, if n ∈ A i then d i else 0
  let q (n : ℤ) := ∑ i ∈ I, if n ∈ A i then d i else 0
  have hterm (n : ℤ) (i : ℕ × ℕ) : 0 ≤ if n ∈ A i then d i else 0 := by
    split
    · exact increment_nonneg hε hu _
    · exact le_refl _
  have hv0 (n : ℤ) : 0 ≤ v n := Finset.sum_nonneg (fun i _ ↦ hterm n i)
  have hvq (n : ℤ) : v n ≤ q n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hterm n i)
  have hq {n : ℤ} (hn : n ∈ s) : q n = rounded ε u J (w n) := by
    simp only [q, I, A, level, Finset.mem_filter, hn, true_and, d, rounded]
    change (∑ i ∈ (Finset.range K ×ˢ Finset.range J), _) = _
    rw [Finset.sum_product (Finset.range K) (Finset.range J)]
    rw [Finset.sum_eq_single (b n)]
    · simp
    · intro k _ hne
      simp [hne.symm]
    · exact fun h ↦ (h (Finset.mem_range.mpr (hb n hn))).elim
  have hvw {n : ℤ} (hn : n ∈ s) : v n ≤ w n :=
    (hvq n).trans (by rw [hq hn]; exact rounded_le hε hu (p.nonneg n) J)
  have heq {n : ℤ} (hn : n ∉ small) : v n = q n := by
    change (∑ i ∈ good, _) = ∑ i ∈ I, _
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
    have hminor : ((A i).card : ℝ) < m := lt_of_not_ge fun h ↦
      hni (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hik := Finset.mem_product.mp hi
    have hsubset : A i ⊆ small := hBad (Finset.mem_range.mp hik.1)
      (Finset.mem_filter.mpr ⟨hik.2, hminor⟩)
    exact if_neg (fun h ↦ hn (hsubset h))
  have hpoint (n : ℤ) (hn : n ∈ s) :
      w n - v n ≤ ε + (σ / 16) * w n + (if n ∈ small then w n else 0) := by
    have hh : w n - q n ≤ ε + (σ / 16) * w n := by
      have h := rounded_error hε hu (p.nonneg n) ((coeff_le_one p n hn).trans_lt hJ)
      rw [hq hn, show σ / 16 = u - 1 by dsimp [u]; ring]
      exact h
    by_cases h : n ∈ small
    · rw [if_pos h]
      have h0 : 0 ≤ w n := p.nonneg n
      have h1 : 0 ≤ (σ / 16) * w n := by positivity
      linarith [hv0 n]
    · rw [if_neg h, add_zero, heq h]
      exact hh
  have herr : ∑ n ∈ s, (w n - v n) ≤ σ / 4 := calc
    _ ≤ ∑ n ∈ s, (ε + (σ / 16) * w n + (if n ∈ small then w n else 0)) :=
      Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * ε + σ / 16 + ∑ n ∈ small, w n := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      rw [filter_mem_eq hsmallSub]
      simp [s, w, p.mass_one]
    _ ≤ σ / 4 := by
      have hh := sum_on_small_set p small hsmallSub hsmallCard hsmall hσ.le
      linarith
  have hmass : ∑ i ∈ good, d i * ((A i).card : ℝ) ≤ 1 := calc
    _ = ∑ n ∈ s, v n := by
      unfold v
      rw [Finset.sum_comm (s := s) (t := good)]
      simp only [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [filter_mem_eq (hAs i)]
      simp [mul_comm]
    _ ≤ ∑ n ∈ s, w n := Finset.sum_le_sum fun _ hn ↦ hvw hn
    _ = 1 := p.mass_one
  refine ⟨good.image A, (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq ?_,
    ?_, ?_⟩
  · simp [I]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
    refine ⟨hm, hAs i, i.1, Finset.mem_range.mp (Finset.mem_product.mp hi).1, ?_⟩
    exact fun n hn ↦ ((Finset.mem_filter.mp hn).2).1
  · intro α hα
    by_contra h
    have hgood (i : ℕ × ℕ) (hi : i ∈ good) : ‖setFourier (A i) α‖ ≤ (σ / 2) * (A i).card :=
      le_of_lt (lt_of_not_ge fun hh ↦ h (Set.mem_iUnion.mpr ⟨A i, Set.mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hh⟩⟩))
    have hone : ‖fourierSum s v α‖ ≤ σ / 2 := by
      rw [fourier_of_layers s good A d (fun i _ ↦ hAs i)]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ good, (σ / 2) * (d i * (A i).card) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hd := increment_nonneg hε hu i.2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
          simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hgood i hi) hd
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hmass
    have hdiff := (norm_fourier_sub_le s w v (fun _ hn ↦ hvw hn) α).trans herr
    have htri := norm_sub_le (fourierSum s w α - fourierSum s v α) (-fourierSum s v α)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    change σ ≤ ‖fourierSum s w α‖ at hα
    linarith

private theorem geometric_count {Y : ℕ} (hY : 1 ≤ Y) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    1 < threshold (1 / (Y : ℝ)^3) (1 + σ / 16) (⌈96 * Real.log Y / σ⌉₊ + 1) := by
  let u : ℝ := 1 + σ / 16
  have hu : 0 < u := by dsimp [u]; linarith
  have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlog : σ / 32 ≤ Real.log u := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hi
    have hcalc : u⁻¹ - 1 ≤ -(σ / 32) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hu]
      dsimp [u]
      nlinarith
    linarith
  have hbase : 0 ≤ 96 * Real.log (Y : ℝ) / σ := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hY))) hσ.le
  have hJ : 96 * Real.log (Y : ℝ) / σ < (↑(⌈96 * Real.log (Y : ℝ) / σ⌉₊ + 1) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (96 * Real.log (Y : ℝ) / σ)]
  have hmul : 3 * Real.log (Y : ℝ) < (↑(⌈96 * Real.log (Y : ℝ) / σ⌉₊ + 1) : ℝ) * Real.log u := calc
    3 * Real.log (Y : ℝ) = (96 * Real.log (Y : ℝ) / σ) * (σ / 32) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hbase
    _ < _ := mul_lt_mul_of_pos_right hJ (by linarith)
  have hp : 0 < threshold (1 / (Y : ℝ)^3) u (⌈96 * Real.log (Y : ℝ) / σ⌉₊ + 1) :=
    mul_pos (by positivity) (pow_pos hu _)
  apply (Real.log_lt_log_iff (by norm_num) hp).mp
  rw [Real.log_one, threshold, Real.log_mul (by positivity : (1 / (Y : ℝ)^3) ≠ 0) (pow_ne_zero _ hu.ne'),
    Real.log_div one_ne_zero (pow_ne_zero _ hY0.ne'), Real.log_one, Real.log_pow, Real.log_pow]
  norm_num
  have hh : 3 * Real.log (Y : ℝ) < ((⌈96 * Real.log (Y : ℝ) / σ⌉₊ : ℝ) + 1) * Real.log u := by
    exact_mod_cast hmul
  linarith only [hh]

private theorem shift_fourier (A : Finset ℤ) (t : ℤ) (α : Torus) :
    ‖setFourier (A.map (Equiv.addRight t).toEmbedding) α‖ = ‖setFourier A α‖ := by
  rw [setFourier, Finset.sum_map]
  change ‖∑ n ∈ A, phase (n + t) α‖ = ‖setFourier A α‖
  simp only [setFourier, phase_add, ← Finset.sum_mul, norm_mul, norm_phase, mul_one]

/-- The cover with a power loss in the inverse threshold, used for growing moments. -/
theorem l20_scaledSpectrumCover {a₀ a₁ C s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2)
    (ha : a₀ + 2*s < a₁) : ∀ᶠ Y : ℕ in atTop, ∀ (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((Y : ℝ) * logScale Y ^ C) → p.squareMass ≤ (Y : ℝ) ^ (-a₁) →
      0 < σ → σ⁻¹ ≤ (Y:ℝ)^s * logScale Y^C → σ ≤ 1 →
      ∃ A : Finset (Finset ℤ), (A.card : ℝ) ≤ 198 * (Y:ℝ)^s * logScale Y ^ (2 * C + 1) ∧
        (∀ a ∈ A, (Y : ℝ)^a₀ ≤ (a.card : ℝ) ∧ (↑a : Set ℤ) ⊆ Set.Icc (Y : ℤ) (2 * Y)) ∧
        S p σ ⊆ ⋃ a ∈ A, setSpectrum a (σ / 2) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    logScale_power_bound (r := 2 * C) (e := 2-s) (η := 1 / 32) (by linarith) (by linarith) (by norm_num),
    logScale_power_bound (r := 3 * C) (e := a₁ - a₀ - 2*s) (η := 1 / 128)
      (by linarith) (by linarith) (by norm_num)] with Y hY hCut hSmall
  intro p σ hspan hmass hσ hσinv hσ1
  let L := logScale Y
  have hL : 1 ≤ L := logScale_one_le hY
  have hL0 : 0 < L := by linarith
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL (by linarith)
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : 0 < (Y : ℝ) := by linarith
  have hYpow : 1 ≤ (Y:ℝ)^s := Real.one_le_rpow hY1 hs
  obtain ⟨m, hm⟩ := hspan
  let K := ⌊L ^ C⌋₊ + 1
  let J := ⌈96 * Real.log (Y : ℝ) / σ⌉₊ + 1
  let b (n : ℤ) := (n - m).toNat / (Y + 1)
  have hKlo : L ^ C < (K : ℝ) := by simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (L ^ C)
  have hK : (K : ℝ) ≤ 2 * L ^ C := by
    have hf := Nat.floor_le (show 0 ≤ L ^ C by positivity)
    dsimp [K]
    push_cast
    linarith
  have hb (n : ℤ) (hn : n ∈ p.coeff.support) : b n < K := by
    obtain ⟨hlo, hhi⟩ := hm n hn
    have hcast : (((n - m).toNat : ℕ) : ℝ) = ((n - m : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n - m by omega)
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < Y + 1)).mpr
    apply (show ((n - m).toNat : ℝ) < (K : ℝ) * ((Y : ℝ) + 1) → _ from fun h ↦ by
      exact_mod_cast h)
    rw [hcast]
    calc
      ((n - m : ℤ) : ℝ) ≤ (Y : ℝ) * L ^ C := hhi
      _ < (Y : ℝ) * K := mul_lt_mul_of_pos_left hKlo hY0
      _ ≤ (K : ℝ) * ((Y : ℝ) + 1) := by nlinarith
  have hCard : (p.coeff.support.card : ℝ) ≤ 2 * (Y : ℝ) * L ^ C := by
    let N := ⌊(Y : ℝ) * L ^ C⌋₊
    have hsubset : p.coeff.support ⊆ Finset.Icc m (m + (N : ℤ)) := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := hm n hn
      refine Finset.mem_Icc.mpr ⟨hlo, ?_⟩
      have hc : ((n - m).toNat : ℝ) = ((n - m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n - m by omega)
      have hnN : (n - m).toNat ≤ N := Nat.le_floor (hc ▸ hhi)
      omega
    have hc := Finset.card_le_card hsubset
    have hIcc : (Finset.Icc m (m + (N : ℤ))).card = N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hIcc] at hc
    have hc' : (p.coeff.support.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hc
    have hf : (N : ℝ) ≤ (Y : ℝ) * L ^ C := Nat.floor_le (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le hY1 hLC]
  have hcut : (p.coeff.support.card : ℝ) * (1 / (Y : ℝ)^3) ≤ σ / 16 := by
    have hLL : L ^ (2 * C) = L ^ C * L ^ C := by rw [two_mul, Real.rpow_add hL0]
    change L ^ (2 * C) ≤ (1 / 32) * (Y : ℝ) ^ (2-s) at hCut
    rw [hLL] at hCut
    rw [show σ / 16 = (1 / 16) * σ by ring]
    apply (div_le_iff₀ hσ).mp
    calc
      (p.coeff.support.card : ℝ) * (1 / (Y : ℝ)^3) / σ
          ≤ (2 * (Y : ℝ) * L ^ C) * (1 / (Y : ℝ)^3) * ((Y:ℝ)^s * L ^ C) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCard (by positivity)) hσinv
          (inv_nonneg.mpr hσ.le) (by positivity)
      _ ≤ _ := by
        have hYpow' : (Y:ℝ)^2 / (Y:ℝ)^s = (Y:ℝ)^(2-s) := by rw [Real.rpow_sub hY0, Real.rpow_two]
        rw [← hYpow'] at hCut
        have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hY0 s)).1 (by
          simpa only [mul_div_assoc] using hCut : L^C*L^C ≤ ((1/32)*(Y:ℝ)^2)/(Y:ℝ)^s)
        rw [show (2 * (Y : ℝ) * L ^ C) * (1 / (Y : ℝ)^3) * ((Y:ℝ)^s * L^C) =
            2 * ((L ^ C * L ^ C)* (Y:ℝ)^s) / (Y : ℝ)^2 by field_simp]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [hh]
  have hsmall : (K : ℝ) * (Y : ℝ)^a₀ * p.squareMass ≤ (σ / 8)^2 := by
    have hm0 : 0 ≤ p.squareMass := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hpow : 0 < (Y : ℝ) ^ (a₁ - a₀) := Real.rpow_pos_of_pos hY0 _
    have hLcube : L ^ (3 * C) = (L ^ C)^3 := by
      rw [show 3 * C = C + C + C by ring, Real.rpow_add hL0, Real.rpow_add hL0]; ring
    have hYinv : (Y : ℝ)^a₀ * (Y : ℝ)^(-a₁) = ((Y : ℝ)^(a₁ - a₀))⁻¹ := by
      rw [← Real.rpow_add hY0, ← Real.rpow_neg hY0.le]
      congr 1
      ring
    have hmain : (K : ℝ) * (Y : ℝ)^a₀ * p.squareMass ≤ (2 * L ^ C) / (Y : ℝ) ^ (a₁ - a₀) := calc
      _ ≤ (2 * L ^ C) * (Y : ℝ)^a₀ * (Y : ℝ)^(-a₁) := by
        gcongr
      _ = _ := by rw [mul_assoc, hYinv, div_eq_mul_inv]
    have hlt : (2 * L ^ C) / (Y : ℝ) ^ (a₁ - a₀) * ((Y:ℝ)^s * L^C)^2 ≤ 1/64 := by
      have hp' : (Y:ℝ)^(a₁-a₀) / (Y:ℝ)^(2*s) = (Y:ℝ)^(a₁-a₀-2*s) := (Real.rpow_sub hY0 _ _).symm
      change L^(3*C) ≤ (1/128) * (Y:ℝ)^(a₁-a₀-2*s) at hSmall
      rw [hLcube, ← hp', ← mul_div_assoc] at hSmall
      have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hY0 (2*s))).1 hSmall
      have hp2 : ((Y:ℝ)^s)^2 = (Y:ℝ)^(2*s) := by
        rw [pow_two, ← Real.rpow_add hY0]
        congr 1
        ring
      rw [div_mul_eq_mul_div, div_le_iff₀ hpow, mul_pow, hp2]
      nlinarith only [hh]
    have hb := hmain.trans (show _ ≤ (σ/8)^2 by
      have hb : (σ⁻¹)^2 ≤ ((Y:ℝ)^s * L^C)^2 := pow_le_pow_left₀ (inv_nonneg.mpr hσ.le) hσinv _
      have hh := (mul_le_mul_of_nonneg_left hb (show 0 ≤ (2*L^C)/(Y:ℝ)^(a₁-a₀) by positivity)).trans hlt
      have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg σ)
      rw [show (2*L^C)/(Y:ℝ)^(a₁-a₀)*(σ⁻¹)^2 * σ^2 = (2*L^C)/(Y:ℝ)^(a₁-a₀) by field_simp] at hh'
      exact hh'.trans_eq (by ring))
    exact hb
  obtain ⟨A, hA, hsets, hcover⟩ := finite_cover p hσ (by positivity) (by positivity) K J b hb
    (geometric_count hY hσ hσ1) hcut hsmall
  -- Choose the common block index, with a default used outside the covering family.
  let block (a : Finset ℤ) : ℕ := if h : a ∈ A then (hsets a h).2.2.choose else 0
  let t (a : Finset ℤ) : ℤ := (Y : ℤ) - (m + (block a : ℤ) * (Y + 1))
  let moved (a : Finset ℤ) := a.map (Equiv.addRight (t a)).toEmbedding
  have hJbound : (J : ℝ) ≤ 99 * (Y:ℝ)^s * L ^ (C + 1) := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 96 * Real.log (Y : ℝ) / σ from by
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hY1)) hσ.le)
    have hlog : Real.log (Y : ℝ) ≤ L := by
      have hh := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      rw [show L = 1 + Real.log (2 * (Y : ℝ)) by rfl, Real.log_mul (by norm_num) hY0.ne']
      linarith
    have hh : 96 * Real.log (Y : ℝ) / σ ≤ 96 * (Y:ℝ)^s * L ^ (C + 1) := by
      rw [div_eq_mul_inv, Real.rpow_add hL0, Real.rpow_one]
      nlinarith [mul_le_mul hlog hσinv (inv_nonneg.mpr hσ.le) hL0.le]
    have hLpow := Real.one_le_rpow hL (show 0 ≤ C + 1 by linarith)
    dsimp [J]
    push_cast
    linarith [one_le_mul_of_one_le_of_one_le hYpow hLpow]
  refine ⟨A.image moved, ?_, ?_, ?_⟩
  · have hcard : ((A.image moved).card : ℝ) ≤ (K : ℝ) * J := by
      exact_mod_cast (Finset.card_image_le.trans hA)
    refine hcard.trans ?_
    calc
      (K : ℝ) * J ≤ (2 * L ^ C) * (99 * (Y:ℝ)^s * L ^ (C + 1)) := by gcongr
      _ = 198 * (Y:ℝ)^s * (L ^ C * L ^ (C + 1)) := by ring
      _ = 198 * (Y:ℝ)^s * L ^ (2 * C + 1) := by
        rw [← Real.rpow_add hL0, show C + (C + 1) = 2 * C + 1 by ring]
  · intro a ha
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨by simpa [moved] using (hsets a haA).1, ?_⟩
    intro x hx
    have hx' : x ∈ moved a := hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx'
    have hn' : b n = block a := by simpa only [block, dif_pos haA] using (hsets a haA).2.2.choose_spec.2 n hn
    have hnSupp : n ∈ p.coeff.support := (hsets a haA).2.1 hn
    have hnlo := (hm n hnSupp).1
    have hl := Nat.div_mul_le_self (n - m).toNat (Y + 1)
    have hr := Nat.lt_mul_div_succ (n - m).toNat (by omega : 0 < Y + 1)
    change b n * (Y + 1) ≤ (n - m).toNat at hl
    rw [hn'] at hl
    have hr' : (n - m).toNat < (block a + 1) * (Y + 1) := by
      simpa only [Nat.mul_comm (Y + 1), ← hn'] using hr
    have hcast := Int.toNat_of_nonneg (show 0 ≤ n - m by omega)
    have hlZ : (block a : ℤ) * ((Y : ℤ) + 1) ≤ n - m := by
      rw [← hcast]; exact_mod_cast hl
    have hrZ : n - m < ((block a : ℤ) + 1) * ((Y : ℤ) + 1) := by
      rw [← hcast]; exact_mod_cast hr'
    rw [add_mul, one_mul] at hrZ
    change (Y : ℤ) ≤ n + t a ∧ n + t a ≤ 2 * (Y : ℤ)
    dsimp only [t]
    constructor <;> omega
  · intro α hα
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover hα)
    obtain ⟨ha, hαa⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨moved a, Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩⟩
    simpa only [setSpectrum, Set.mem_ofPred_eq, moved, Finset.card_map, shift_fourier] using hαa

/-- L20, with a uniform explicit bound of `198 * L_Y^(2*C+1)` on the number of sets. -/
theorem l20_probSpectrumCover {a₀ a₁ C : ℝ} (_ha₀ : 0 < a₀) (ha : a₀ < a₁) (_ha₁ : a₁ < 1)
    (hC : 1 ≤ C) : ∀ᶠ Y : ℕ in atTop, ∀ (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((Y : ℝ) * logScale Y ^ C) → p.squareMass ≤ (Y : ℝ) ^ (-a₁) →
      (logScale Y) ^ (-C) ≤ σ → σ ≤ 1 →
      ∃ A : Finset (Finset ℤ), (A.card : ℝ) ≤ 198 * logScale Y ^ (2 * C + 1) ∧
        (∀ a ∈ A, (Y : ℝ)^a₀ ≤ (a.card : ℝ) ∧ (↑a : Set ℤ) ⊆ Set.Icc (Y : ℤ) (2 * Y)) ∧
        S p σ ⊆ ⋃ a ∈ A, setSpectrum a (σ / 2) := by
  filter_upwards [l20_scaledSpectrumCover (s := 0) hC (by norm_num) (by norm_num)
    (by simpa only [mul_zero, add_zero] using ha),eventually_ge_atTop (1:ℕ)] with Y h hY
  intro p σ hs hm hlo hhi
  have hL := zero_lt_one.trans_le (logScale_one_le hY)
  have hσ := (Real.rpow_pos_of_pos hL _).trans_le hlo
  have hσi : σ⁻¹ ≤ logScale Y^C := by
    rw [Real.rpow_neg hL.le] at hlo
    exact (inv_le_comm₀ hσ (Real.rpow_pos_of_pos hL _)).mpr hlo
  simpa only [Real.rpow_zero, mul_one, one_mul] using h p σ hs hm hσ (by simpa only [Real.rpow_zero, one_mul] using hσi) hhi

private theorem lintegral_cover_le {A : Finset (Finset ℤ)} {B : Set Torus} {η : ℝ}
    (h : B ⊆ ⋃ a ∈ A, setSpectrum a η) (H : Set Torus) (g : Torus → ℝ≥0∞) (M : ℝ≥0∞)
    (hg : ∀ a ∈ A, ∫⁻ α in H ∩ setSpectrum a η, g α ∂haar ≤ M) :
    ∫⁻ α in H ∩ B, g α ∂haar ≤ A.card * M := by
  classical
  let T (a : Finset ℤ) := H ∩ setSpectrum a η
  have hsum (U : Finset (Finset ℤ)) :
      ∫⁻ α in ⋃ a ∈ U, T a, g α ∂haar ≤ ∑ a ∈ U, ∫⁻ α in T a, g α ∂haar := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [show (⋃ b ∈ insert a U, T b) = T a ∪ ⋃ b ∈ U, T b by ext x; simp,
        Finset.sum_insert ha]
      exact (lintegral_union_le g _ _).trans (add_le_add_right ih _)
  have hsub : H ∩ B ⊆ ⋃ a ∈ A, T a := by
    intro α hα
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (h hα.2)
    obtain ⟨ha, hspec⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hα.1, hspec⟩⟩
  calc
    _ ≤ ∫⁻ α in ⋃ a ∈ A, T a, g α ∂haar := lintegral_mono_set hsub
    _ ≤ ∑ a ∈ A, ∫⁻ α in T a, g α ∂haar := hsum A
    _ ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hg
    _ = _ := by simp [nsmul_eq_mul]

/-- The same covering family transfers a uniform weighted integral bound at a common height.
The nonnegative integral also handles measurable functions before integrability is known. -/
theorem l20_integralTransfer {a₀ a₁ C δ : ℝ} (ha₀ : 0 < a₀) (ha : a₀ < a₁) (ha₁ : a₁ < 1)
    (hC : 1 ≤ C) (hδ : 0 < δ) : ∀ᶠ Y : ℕ in atTop, ∀ (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((Y : ℝ) * logScale Y ^ C) → p.squareMass ≤ (Y : ℝ) ^ (-a₁) →
      (logScale Y) ^ (-C) ≤ σ → σ ≤ 1 →
      ∃ A : Finset (Finset ℤ), (A.card : ℝ) ≤ 198 * logScale Y ^ (2 * C + 1) ∧
        (∀ a ∈ A, (Y : ℝ)^a₀ ≤ (a.card : ℝ) ∧ (↑a : Set ℤ) ⊆ Set.Icc (Y : ℤ) (2 * Y)) ∧
        S p σ ⊆ (⋃ a ∈ A, setSpectrum a (σ / 2)) ∧
        ∀ (H : Set Torus) (g : Torus → ℝ≥0∞) (D : ℝ), 0 ≤ D →
          (∀ a ∈ A, ∫⁻ α in H ∩ setSpectrum a (σ / 2), g α ∂haar ≤
            ENNReal.ofReal (D * (Y : ℝ) ^ (1 - δ))) →
          ∫⁻ α in H ∩ S p σ, g α ∂haar ≤ ENNReal.ofReal (D * (Y : ℝ) ^ (1 - δ / 2)) := by
  filter_upwards [l20_probSpectrumCover ha₀ ha ha₁ hC, eventually_ge_atTop (1 : ℕ),
    logScale_power_bound (r := 2 * C + 1) (e := δ / 2) (η := 1 / 198)
      (by linarith) (by linarith) (by norm_num)] with Y hcover hY hlog
  intro p σ hspan hmass hσ hσ1
  obtain ⟨A, hA, hsets, hs⟩ := hcover p σ hspan hmass hσ hσ1
  refine ⟨A, hA, hsets, hs, ?_⟩
  intro H g D hD hg
  have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hcard : (A.card : ℝ) ≤ (Y : ℝ) ^ (δ / 2) := by linarith
  refine (lintegral_cover_le hs H g _ hg).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Y : ℝ) ^ (δ / 2) * (D * (Y : ℝ) ^ (1 - δ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hY0, show δ / 2 + (1 - δ) = 1 - δ / 2 by ring]

/-- Uniform transfer when `σ⁻¹` has a small power loss in scale. -/
theorem l20_scaledIntegralTransfer {a₀ a₁ C s δ : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hs₂ : s < 2)
    (ha : a₀+2*s < a₁) (hδ : s < δ) : ∀ᶠ Y : ℕ in atTop, ∀ (p : ProbabilityWeight) (σ : ℝ),
      p.HasSpanAtMost ((Y:ℝ)*logScale Y^C) → p.squareMass ≤ (Y:ℝ)^(-a₁) →
      0 < σ → σ⁻¹ ≤ (Y:ℝ)^s*logScale Y^C → σ ≤ 1 →
      ∀ (H : Set Torus) (g : Torus → ℝ≥0∞) (D : ℝ), 0 ≤ D →
      (∀ a : Finset ℤ, (Y:ℝ)^a₀ ≤ (a.card:ℝ) → (↑a : Set ℤ) ⊆ Set.Icc (Y:ℤ) (2*Y) →
        (∫⁻ α in H ∩ setSpectrum a (σ/2), g α ∂haar) ≤ ENNReal.ofReal (D*(Y:ℝ)^(1-δ))) →
      (∫⁻ α in H ∩ S p σ, g α ∂haar) ≤ ENNReal.ofReal (D*(Y:ℝ)^(1-(δ-s)/2)) := by
  filter_upwards [l20_scaledSpectrumCover hC hs hs₂ ha, eventually_ge_atTop (1:ℕ),
    logScale_power_bound (r := 2*C+1) (e := (δ-s)/2) (η := 1/198)
      (by linarith) (by linarith) (by norm_num)] with Y hcover hY hlog
  intro p σ hspan hmass hσ hi hσ1 H g D hD hg
  obtain ⟨A,hA,hsets,hc⟩ := hcover p σ hspan hmass hσ hi hσ1
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hc' : (A.card:ℝ) ≤ (Y:ℝ)^(s+(δ-s)/2) := by
    rw [Real.rpow_add hY0]
    refine hA.trans ?_
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 198*(Y:ℝ)^s by positivity)
    nlinarith only [h]
  refine (lintegral_cover_le hc H g _ (fun a ha ↦ hg a (hsets a ha).1 (hsets a ha).2)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Y:ℝ)^(s+(δ-s)/2)*(D*(Y:ℝ)^(1-δ)) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hY0]
      congr 2
      ring

#print axioms l20_probSpectrumCover
#print axioms l20_scaledSpectrumCover
#print axioms l20_integralTransfer
#print axioms l20_scaledIntegralTransfer

end

end GoldbachT12
