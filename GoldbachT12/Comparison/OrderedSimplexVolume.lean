import GoldbachT12.Comparison.OrderedSimplexMap

/-! The volume of the ordered truncated sum-one slice in projected coordinates. -/

open MeasureTheory Set
open scoped BigOperators

namespace GoldbachT12.T12

def orderedTruncatedSlice (m : ℕ) (t : ℝ) : Set (Fin (m+1) → ℝ) :=
  {y | t ≤ y 0 ∧ Monotone y ∧ y (Fin.last m) ≤ 1-∑ i, y i}

private theorem orderedGapMap_zero {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ) :
    orderedGapMap (m+1) t x 0 = t + x 0 / orderedGapWeight (0 : Fin (m+1)) := by
  rw [orderedGapMap_apply]
  change t + ∑ j ∈ Finset.Iic (⊥ : Fin (m+1)), x j / orderedGapWeight j = _
  rw [Finset.Iic_bot, Finset.sum_singleton]
  rfl

private theorem orderedGapMap_succ {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ) (j : Fin m) :
    orderedGapMap (m+1) t x j.succ =
      orderedGapMap (m+1) t x j.castSucc + x j.succ / orderedGapWeight j.succ := by
  rw [orderedGapMap_apply, orderedGapMap_apply]
  have he : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hne : j.succ ∉ Finset.Iic j.castSucc := by
    simp [Fin.le_def]
  rw [he, Finset.sum_insert hne]
  ring

private theorem orderedGapMap_sorted_iff {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ) :
    (t ≤ orderedGapMap (m+1) t x 0 ∧ Monotone (orderedGapMap (m+1) t x)) ↔ ∀ j, 0 ≤ x j := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · rintro ⟨hzero, hs⟩ j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [orderedGapMap_zero] at hzero
      have h : 0 ≤ x 0 / orderedGapWeight (0 : Fin (m+1)) := by linarith only [hzero]
      simpa only [zero_mul] using (le_div_iff₀ (orderedGapWeight_pos (0 : Fin (m+1)))).mp h
    · have hi := hs i
      rw [orderedGapMap_succ] at hi
      have h : 0 ≤ x i.succ / orderedGapWeight i.succ := by linarith only [hi]
      simpa only [zero_mul] using (le_div_iff₀ (orderedGapWeight_pos i.succ)).mp h
  · intro h
    exact ⟨by rw [orderedGapMap_zero]
              linarith only [div_nonneg (h 0) (orderedGapWeight_pos (0 : Fin (m+1))).le],
      fun i ↦ by rw [orderedGapMap_succ]; linarith only [div_nonneg (h i.succ) (orderedGapWeight_pos i.succ).le]⟩

private theorem sum_prefixes {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iic i, f j) = ∑ j : Fin n, (n-j.val : ℕ)*f j := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, if j ≤ i then f j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    _ = ∑ j : Fin n, ∑ i : Fin n, if j ≤ i then f j else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun i ↦ j ≤ i) = Finset.Ici j := by ext i; simp
      rw [he, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]

private theorem orderedGapMap_total {m : ℕ} (t : ℝ) (x : Fin (m+1) → ℝ) :
    (∑ i, orderedGapMap (m+1) t x i) + orderedGapMap (m+1) t x (Fin.last m) =
      ((m+2:ℕ):ℝ)*t + ∑ j, x j := by
  have he : Finset.Iic (Fin.last m) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  simp only [orderedGapMap_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_prefixes, he]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hsum : (∑ j : Fin (m+1), ((m+1-j.val : ℕ):ℝ) * (x j / orderedGapWeight j)) +
      (∑ j : Fin (m+1), x j / orderedGapWeight j) = ∑ j, x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hco : ((m+1-j.val : ℕ):ℝ)+1 = orderedGapWeight j := by
      unfold orderedGapWeight
      exact_mod_cast (show (m+1-j.val : ℕ)+1 = m+1+1-j.val by omega)
    rw [← add_one_mul, hco]
    field_simp [(orderedGapWeight_pos j).ne']
  linarith only [hsum]

theorem orderedTruncatedSlice_eq_image (m : ℕ) (t : ℝ) :
    orderedTruncatedSlice m t =
      orderedGapMap (m+1) t '' coordinateSimplex (m+1) (1-((m+2:ℕ):ℝ)*t) := by
  ext y
  obtain ⟨x, rfl⟩ := (orderedGapMap (m+1) t).surjective y
  have hy : orderedGapMap (m+1) t x (Fin.last m) ≤ 1-∑ i, orderedGapMap (m+1) t x i ↔
      ∑ i, x i ≤ 1-((m+2:ℕ):ℝ)*t := by
    rw [le_sub_iff_add_le, add_comm, orderedGapMap_total]
    constructor <;> intro h <;> linarith only [h]
  rw [(orderedGapMap (m+1) t).injective.mem_set_image]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
  rw [← and_assoc, orderedGapMap_sorted_iff, hy]

theorem orderedTruncatedSlice_volume_real (m : ℕ) (t : ℝ) (ht : ((m+2:ℕ):ℝ)*t ≤ 1) :
    volume.real (orderedTruncatedSlice m t) =
      (1-((m+2:ℕ):ℝ)*t)^(m+1) / (((m+1).factorial : ℝ) * (m+2).factorial) := by
  rw [orderedTruncatedSlice_eq_image]
  exact orderedGapMap_volume t (sub_nonneg.mpr ht)

theorem orderedTruncatedSlice_isCompact (m : ℕ) (t : ℝ) : IsCompact (orderedTruncatedSlice m t) := by
  rw [orderedTruncatedSlice_eq_image]
  exact (coordinateSimplex_isCompact _ _).image (simplexAffineMap_continuous _ _)

#print axioms orderedTruncatedSlice_eq_image
#print axioms orderedTruncatedSlice_volume_real
#print axioms orderedTruncatedSlice_isCompact

end GoldbachT12.T12
