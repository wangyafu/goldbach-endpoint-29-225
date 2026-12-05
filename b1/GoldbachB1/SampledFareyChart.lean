import GoldbachB1.ContinuousGrid
import Goldbach.SieveRangeDefs

/-! Use the upstream arc at the grid endpoint as the Farey chart on its full cell. -/

open Set MeasureTheory Finset

namespace GoldbachT12.B1

open L15

noncomputable section

private def meshRepresentative (α : Torus) : ℝ :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0 α).val

private theorem measurable_meshRepresentative : Measurable meshRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private theorem meshRepresentative_mem (α : Torus) : meshRepresentative α ∈ Ico (0 : ℝ) 1 := by
  simpa only [meshRepresentative, zero_add] using (AddCircle.measurableEquivIco (1 : ℝ) 0 α).property

private theorem meshRepresentative_coe (α : Torus) : (meshRepresentative α : Torus) = α :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0).symm_apply_apply α

private theorem meshRepresentative_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    meshRepresentative (x : Torus) = x := by
  let e := AddCircle.measurableEquivIco (1 : ℝ) 0
  let q : Ico (0 : ℝ) (0 + 1) := ⟨x, by simpa only [zero_add] using hx⟩
  exact congrArg Subtype.val (e.apply_symm_apply q)

private def sampledIndex (X : ℕ) (α : Torus) : ℕ := ⌊(Goldbach.P X : ℝ) * meshRepresentative α⌋₊

private theorem measurable_sampledIndex (X : ℕ) : Measurable (sampledIndex X) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_meshRepresentative)

private theorem sampled_P_pos (X : ℕ) : 0 < Goldbach.P X := by unfold Goldbach.P; positivity

private theorem sampled_P_ge (X : ℕ) : (X : ℝ) ≤ Goldbach.P X := by
  simp only [Goldbach.P, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  nlinarith only [sq_nonneg ((X : ℝ) - 1), sq_nonneg (X : ℝ), Nat.cast_nonneg (α := ℝ) X]

private theorem sampled_den_mul_X_le {X k : ℕ} (hX : 3 ≤ X) :
    ((Goldbach.chosenArc X k).val.q : ℝ) * (X : ℝ) ≤ Goldbach.P X := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hq := (Goldbach.chosenArc X k).property hX |>.2.1
  have hqs : ((Goldbach.chosenArc X k).val.q : ℝ) ≤ Real.sqrt X :=
    (Nat.cast_le.mpr hq).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqx := hqs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hp : (X : ℝ) ^ 2 ≤ Goldbach.P X := by
    simp only [Goldbach.P, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [sq_nonneg (X : ℝ)]
  exact (mul_le_mul_of_nonneg_right hqx (Nat.cast_nonneg X)).trans (by simpa only [pow_two] using hp)

/-- The rational center is constant on each cell, and the offset varies by
exactly the displacement from the grid endpoint. -/
def sampledWideFareyChart (X : ℕ) (hX : 3 ≤ X) : WideFareyChart X := by
  let index := sampledIndex X
  let data (α : Torus) := (Goldbach.chosenArc X (index α)).val
  let β (α : Torus) := (data α).β + (meshRepresentative α - Goldbach.α_k X (index α))
  have hn : Measurable (fun α : Torus ↦ ((data α).num : ℤ)) :=
    (measurable_of_countable (fun k : ℕ ↦ ((Goldbach.chosenArc X k).val.num : ℤ))).comp
      (measurable_sampledIndex X)
  have hq : Measurable (fun α : Torus ↦ (data α).q) :=
    (measurable_of_countable (fun k : ℕ ↦ (Goldbach.chosenArc X k).val.q)).comp (measurable_sampledIndex X)
  have hβ : Measurable β :=
    ((measurable_of_countable (fun k : ℕ ↦ (Goldbach.chosenArc X k).val.β)).comp
      (measurable_sampledIndex X)).add (measurable_meshRepresentative.sub
        ((measurable_of_countable (Goldbach.α_k X)).comp (measurable_sampledIndex X)))
  have hArc (α : Torus) := (Goldbach.chosenArc X (index α)).property hX
  have hQ : Goldbach.Q X = Nat.sqrt X := Real.nat_floor_real_sqrt_eq_nat_sqrt
  refine ⟨⟨fun α ↦ ((data α).num : ℤ), fun α ↦ (data α).q, β, hn, hq, hβ,
    fun α ↦ (hArc α).1, fun α ↦ hQ ▸ (hArc α).2.1,
    fun α ↦ by simpa only [Int.natAbs_natCast] using (hArc α).2.2.1, ?_⟩, ?_⟩
  · intro α
    let d := data α
    have ha : Goldbach.α_k X (index α) = (d.num : ℝ) / d.q + d.β + d.shift := (hArc α).2.2.2.2
    have he : meshRepresentative α = (d.num : ℝ) / d.q + β α + d.shift := by
      dsimp only [β, d] at ha ⊢
      linarith only [ha]
    have hshift : (((d.shift : ℤ) : ℝ) : Torus) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨d.shift, by simp⟩
    have h := congrArg (fun x : ℝ ↦ (x : Torus)) he
    rw [AddCircle.coe_add, hshift, add_zero, meshRepresentative_coe] at h
    simpa only [d, Int.cast_natCast] using h.symm
  · intro α
    let d := data α
    have hcell : meshRepresentative α ∈ meshCell (Goldbach.P X) (index α) :=
      (meshCell_cover (sampled_P_pos X) (meshRepresentative_mem α)).2
    have hmove : |meshRepresentative α - Goldbach.α_k X (index α)| ≤ 1 / (Goldbach.P X : ℝ) :=
      meshCell_distance hcell
    have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq₀ : (0 : ℝ) < d.q := Nat.cast_pos.mpr (hArc α).1
    have hs := Real.sqrt_pos.mpr hx
    have hq' : (d.q : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr (hArc α).2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hProd : (d.q : ℝ) * Real.sqrt X ≤ (Goldbach.P X : ℝ) :=
      ((mul_le_mul_of_nonneg_right hq' hs.le).trans_eq (Real.mul_self_sqrt hx.le)).trans (sampled_P_ge X)
    have hS : Real.sqrt (X : ℝ) ≤ (Goldbach.Q X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hβ0 : |d.β| ≤ 1 / ((d.q : ℝ) * Real.sqrt X) := by
      refine (hArc α).2.2.2.1.trans (one_div_le_one_div_of_le (mul_pos hq₀ hs) ?_)
      exact (mul_le_mul_of_nonneg_left hS hq₀.le).trans_eq (mul_comm _ _)
    have hβ1 := hmove.trans (one_div_le_one_div_of_le (mul_pos hq₀ hs) hProd)
    change |d.β + (meshRepresentative α - Goldbach.α_k X (index α))| ≤ 2 / ((d.q : ℝ) * Real.sqrt X)
    exact (abs_add_le _ _).trans ((add_le_add hβ0 hβ1).trans_eq (by ring))

theorem sampledWideFareyChart_height_close {X k : ℕ} (hX : 3 ≤ X) (hk : k < Goldbach.P X)
    {x : ℝ} (hx : x ∈ meshCell (Goldbach.P X) k) :
    |(sampledWideFareyChart X hX).height (x : Torus) - Goldbach.B_k X k| ≤ 1 := by
  have hrepr := meshRepresentative_eq (meshCell_subset (sampled_P_pos X) hk hx)
  have hindex : sampledIndex X (x : Torus) = k := by
    dsimp only [sampledIndex]
    rw [hrepr, meshCell_index (sampled_P_pos X) hx]
  let d := (Goldbach.chosenArc X k).val
  let y := Goldbach.α_k X k
  change |(((Goldbach.chosenArc X (sampledIndex X (x : Torus))).val.q : ℝ) *
    (1 + (X : ℝ) * |(Goldbach.chosenArc X (sampledIndex X (x : Torus))).val.β +
      (meshRepresentative (x : Torus) - Goldbach.α_k X (sampledIndex X (x : Torus)))|)) - Goldbach.B_k X k| ≤ 1
  rw [hindex, hrepr]
  change |(d.q : ℝ) * (1 + (X : ℝ) * |d.β + (x - y)|) - (d.q : ℝ) * (1 + (X : ℝ) * |d.β|)| ≤ 1
  have he : (d.q : ℝ) * (1 + (X : ℝ) * |d.β + (x - y)|) - (d.q : ℝ) * (1 + (X : ℝ) * |d.β|) =
      (d.q : ℝ) * (X : ℝ) * (|d.β + (x - y)| - |d.β|) := by ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d.q : ℝ) * X)]
  have hβ : abs (abs (d.β + (x - y)) - abs d.β) ≤ |x - y| := by
    simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (d.β + (x - y)) d.β
  calc
    _ ≤ (d.q : ℝ) * (X : ℝ) * |x - y| := mul_le_mul_of_nonneg_left hβ (by positivity)
    _ ≤ (d.q : ℝ) * (X : ℝ) * (1 / (Goldbach.P X : ℝ)) :=
      mul_le_mul_of_nonneg_left (meshCell_distance hx) (by positivity)
    _ ≤ _ := by
      rw [mul_one_div]
      exact (div_le_one (Nat.cast_pos.mpr (sampled_P_pos X))).mpr (sampled_den_mul_X_le hX)

/-- Low continuous height is covered by the grid sublevel set with one unit
of slack. The grid estimate can therefore be used without any spectrum data. -/
theorem sampledFarey_low_square {X : ℕ} (hX : 3 ≤ X) {R H ε : ℝ} (hRH : R + 1 ≤ H)
    (hε : 0 ≤ ε) {F : Torus → ℂ} (hF : Continuous F)
    (hErr : ∀ k ∈ Goldbach.grid (Goldbach.P X), ∀ x ∈ meshCell (Goldbach.P X) k,
      ‖F (x : Torus) - F ((Goldbach.α_k X k : ℝ) : Torus)‖ ≤ ε) :
    squareIntegral {α | (sampledWideFareyChart X hX).height α < R} F ≤
      2 * Goldbach.gridMean (Goldbach.P X)
        ((Goldbach.grid (Goldbach.P X)).filter fun k ↦ Goldbach.B_k X k < H) (fun x ↦ F (x : Torus)) + 2 * ε ^ 2 := by
  let U : Set Torus := {α | (sampledWideFareyChart X hX).height α < R}
  let E := (Goldbach.grid (Goldbach.P X)).filter fun k ↦ Goldbach.B_k X k < H
  have hE : E ⊆ range (Goldbach.P X) := filter_subset _ _
  have hU : MeasurableSet U := measurableSet_lt
    (farey_height_measurable (sampledWideFareyChart X hX).toFareyChart) measurable_const
  have hCover : ∀ x ∈ liftCircleSet U, ∃ k ∈ E, x ∈ meshCell (Goldbach.P X) k := by
    intro x hx
    obtain ⟨hk, hcell⟩ := meshCell_cover (sampled_P_pos X) hx.1
    have hclose := sampledWideFareyChart_height_close hX (mem_range.mp hk) hcell
    have hy : (sampledWideFareyChart X hX).height (x : Torus) < R := hx.2
    have hLow : Goldbach.B_k X ⌊(Goldbach.P X : ℝ) * x⌋₊ < H := by
      linarith only [(abs_le.mp hclose).1, hy, hRH]
    exact ⟨_, mem_filter.mpr ⟨hk, hLow⟩, hcell⟩
  exact squareIntegral_mesh_cover (sampled_P_pos X) hE hU hF hε hCover
    (fun k hk x hx ↦ hErr k (hE hk) x hx)

/-- A reciprocal-height bound valid at every sample remains valid on its
full cell, with twice its coefficient and the uniform sampling error. -/
theorem sampledFarey_pointwise_envelope {X : ℕ} (hX : 3 ≤ X) {F : Torus → ℂ} {A ε : ℝ}
    (hA : 0 ≤ A) (hgrid : ∀ k ∈ Goldbach.grid (Goldbach.P X),
      ‖F (Goldbach.α_k X k : Torus)‖ ≤ A / Goldbach.B_k X k)
    (herr : ∀ k ∈ Goldbach.grid (Goldbach.P X), ∀ x ∈ meshCell (Goldbach.P X) k,
      ‖F (x : Torus) - F (Goldbach.α_k X k : Torus)‖ ≤ ε) (α : Torus) :
    ‖F α‖ ≤ 2 * A / (sampledWideFareyChart X hX).height α + ε := by
  let x := meshRepresentative α
  let k := ⌊(Goldbach.P X : ℝ) * x⌋₊
  obtain ⟨hk, hcell⟩ := meshCell_cover (sampled_P_pos X) (meshRepresentative_mem α)
  have hα : (x : Torus) = α := meshRepresentative_coe α
  have herr' := herr k hk x hcell
  rw [hα] at herr'
  have hclose := sampledWideFareyChart_height_close hX (mem_range.mp hk) hcell
  rw [hα] at hclose
  have hkheight : 1 ≤ Goldbach.B_k X k := by
    have hq : 1 ≤ ((Goldbach.chosenArc X k).val.q : ℝ) :=
      Nat.one_le_cast.mpr ((Goldbach.chosenArc X k).property hX).1
    exact hq.trans (le_mul_of_one_le_right (by positivity) (by
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (abs_nonneg (Goldbach.chosenArc X k).val.β)
      change 1 ≤ 1 + (X : ℝ) * |(Goldbach.chosenArc X k).val.β|
      linarith only [h]))
  have hheight : 0 < (sampledWideFareyChart X hX).height α :=
    mul_pos (Nat.cast_pos.mpr ((sampledWideFareyChart X hX).denominator_pos α)) (by positivity)
  have hheight_le : (sampledWideFareyChart X hX).height α ≤ 2 * Goldbach.B_k X k := by
    linarith only [(abs_le.mp hclose).2, hkheight]
  have hrat : A / Goldbach.B_k X k ≤ 2 * A / (sampledWideFareyChart X hX).height α := by
    rw [show 2 * A / (sampledWideFareyChart X hX).height α =
      A / ((sampledWideFareyChart X hX).height α / 2) by ring]
    exact div_le_div_of_nonneg_left hA (by positivity) (by linarith only [hheight_le])
  calc
    ‖F α‖ = ‖F (Goldbach.α_k X k : Torus) + (F α - F (Goldbach.α_k X k : Torus))‖ := by
      congr 1
      abel
    _ ≤ ‖F (Goldbach.α_k X k : Torus)‖ + ‖F α - F (Goldbach.α_k X k : Torus)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((hgrid k hk).trans hrat) herr'

#print axioms sampledWideFareyChart
#print axioms sampledWideFareyChart_height_close
#print axioms sampledFarey_low_square
#print axioms sampledFarey_pointwise_envelope

end

end GoldbachT12.B1
