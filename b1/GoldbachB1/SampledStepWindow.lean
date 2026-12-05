import GoldbachB1.ContinuousGrid
import Goldbach.SieveRangeDefs
import Mathlib.Algebra.Order.Chebyshev

/-! Transfer the upstream whole-circle grid window estimates to circle integrals. -/

open Finset Set

namespace GoldbachT12.B1

open L15 L16

noncomputable section

theorem finiteTransform_mesh_error_sq {P k N : ℕ} {x : ℝ} (hx : x ∈ meshCell P k)
    (w : ℕ → ℂ) :
    ‖finiteTransform N w (x : Torus) - finiteTransform N w ((meshPoint P k : ℝ) : Torus)‖ ^ 2 ≤
      (2 * Real.pi * N / (P : ℝ)) ^ 2 * ((N : ℝ) * ∑ n ∈ Ioc 0 N, ‖w n‖ ^ 2) := by
  let a : ℝ := 2 * Real.pi * N / (P : ℝ)
  let s : ℝ := ∑ n ∈ Ioc 0 N, ‖w n‖
  have hs : 0 ≤ s := sum_nonneg fun _ _ ↦ norm_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have he : ‖finiteTransform N w (x : Torus) - finiteTransform N w ((meshPoint P k : ℝ) : Torus)‖ ≤ a * s := by
    refine (finiteTransform_coe_sub_le N w x (meshPoint P k)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hs
    simpa only [a, mul_one_div] using mul_le_mul_of_nonneg_left (meshCell_distance hx)
      (show 0 ≤ 2 * Real.pi * (N : ℝ) by positivity)
  have hcs : s ^ 2 ≤ (N : ℝ) * ∑ n ∈ Ioc 0 N, ‖w n‖ ^ 2 := by
    simpa only [s, Nat.card_Ioc, Nat.sub_zero] using
      (sq_sum_le_card_mul_sum_sq (s := Ioc 0 N) (f := fun n ↦ ‖w n‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg a))

/-- On the upstream grid the sampling loss is of the same size as the
normalized coefficient second moment. -/
theorem finiteTransform_frontier_mesh_error {X k N : ℕ} (hX : 0 < X) (hN : N ≤ 2 * X)
    {x C : ℝ} (hx : x ∈ meshCell (Goldbach.P X) k) (hC : 0 ≤ C) (w : ℕ → ℂ)
    (hcoeff : ∑ n ∈ Ioc 0 N, ‖w n‖ ^ 2 ≤ C * (X : ℝ)) :
    ‖finiteTransform N w (x : Torus) - finiteTransform N w (Goldbach.α_k X k : Torus)‖ ≤
      Real.sqrt (Real.pi ^ 2 * C / 8) := by
  have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hNR : (N : ℝ) ≤ 2 * X := by exact_mod_cast hN
  have hp : (16 : ℝ) * (X : ℝ) ^ 2 ≤ Goldbach.P X := by
    simp only [Goldbach.P, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hp₀ : (0 : ℝ) < Goldbach.P X := (by positivity : 0 < (16 : ℝ) * (X : ℝ) ^ 2).trans_le hp
  have ha : 2 * Real.pi * (N : ℝ) / Goldbach.P X ≤ Real.pi / (4 * X) := by
    calc
      _ ≤ (2 * Real.pi * (2 * X)) / (Goldbach.P X : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNR (by positivity)) hp₀.le
      _ ≤ (2 * Real.pi * (2 * X)) / (16 * (X : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      _ = _ := by field_simp; ring
  have hmul : (N : ℝ) * ∑ n ∈ Ioc 0 N, ‖w n‖ ^ 2 ≤ (2 * X) * (C * X) :=
    mul_le_mul hNR hcoeff (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hsq := (finiteTransform_mesh_error_sq hx w).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2) hmul (by positivity) (by positivity))
  have he : (Real.pi / (4 * (X : ℝ))) ^ 2 * ((2 * X) * (C * X)) = Real.pi ^ 2 * C / 8 := by
    field_simp
    ring
  rw [he] at hsq
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq

private theorem stepWindow_α_k (X d k : ℕ) (w : ℝ) :
    (Goldbach.α_k X k : Torus) ∈ stepWindow d w ↔
      Goldbach.torusDist ((d : ℝ) * Goldbach.α_k X k) ≤ w := by
  change ‖d • (Goldbach.α_k X k : Torus)‖ ≤ w ↔ _
  rw [← AddCircle.coe_nsmul]
  simp only [nsmul_eq_mul, Goldbach.torusDist, UnitAddCircle.norm_eq]

/-- The step-window integral uses the actual `srWitness` on the full upstream
grid, with its width increased by the largest displacement within one cell. -/
theorem squareIntegral_stepWindow_sampled (X d : ℕ) (w : ℝ) {F : Torus → ℂ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ k < Goldbach.P X, ∀ x ∈ meshCell (Goldbach.P X) k,
      ‖F (x : Torus) - F (Goldbach.α_k X k : Torus)‖ ≤ ε) :
    squareIntegral (stepWindow d w) F ≤
      2 * ((∑ k ∈ Goldbach.srWitness X (Goldbach.grid (Goldbach.P X)) d
          (min (1 / 2) (w + (d : ℝ) / Goldbach.P X)), ‖F (Goldbach.α_k X k : Torus)‖ ^ 2) /
        (Goldbach.P X : ℝ)) + 2 * ε ^ 2 := by
  let E := Goldbach.srWitness X (Goldbach.grid (Goldbach.P X)) d (min (1 / 2) (w + (d : ℝ) / Goldbach.P X))
  have hE : E ⊆ range (Goldbach.P X) := filter_subset _ _
  have hp : 0 < Goldbach.P X := by unfold Goldbach.P; positivity
  have hcover : ∀ x ∈ liftCircleSet (stepWindow d w), ∃ k ∈ E, x ∈ meshCell (Goldbach.P X) k := by
    intro x hx
    obtain ⟨hk, hcell⟩ := meshCell_cover hp hx.1
    exact ⟨_, mem_filter.mpr ⟨hk, (stepWindow_α_k X d _ _).mp (meshPoint_mem_stepWindow hcell hx.2)⟩, hcell⟩
  exact squareIntegral_mesh_cover hp hE (measurableSet_stepWindow d w) hF hε hcover
    (fun k hk x hx ↦ herr k (mem_range.mp (hE hk)) x hx)

theorem sampled_stepWidth_le {X d : ℕ} (hX : 0 < X) {w : ℝ} (hw : (d : ℝ) / X ≤ w) :
    max (min (1 / 2) (w + (d : ℝ) / Goldbach.P X)) ((d : ℝ) / X) ≤ 2 * w := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hp : (X : ℝ) ≤ Goldbach.P X := by
    simp only [Goldbach.P, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [sq_nonneg ((X : ℝ) - 1), sq_nonneg (X : ℝ), hx]
  have hw₀ : 0 ≤ w := (by positivity : 0 ≤ (d : ℝ) / X).trans hw
  have hdiv := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d) hx hp).trans hw
  exact max_le (min_le_right _ _ |>.trans (by linarith only [hdiv])) (by linarith only [hw, hw₀])

#print axioms finiteTransform_mesh_error_sq
#print axioms finiteTransform_frontier_mesh_error
#print axioms squareIntegral_stepWindow_sampled
#print axioms sampled_stepWidth_le

end

end GoldbachT12.B1
