import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two changes in each DS6 row can be paid from the same boundary allowance. -/

open Finset

namespace GoldbachT12.B1

/-- A single fine mesh makes both wall-band charges strictly smaller than
the certificate allowance. The two boundary bounds can differ. -/
theorem exists_guarded_boundary_mesh (leftMass rightMass : ℕ → ℝ)
    {roughLeft roughRight leftBudget rightBudget charge allowance : ℝ}
    (hRoughLeft : 0 ≤ roughLeft) (hRoughRight : 0 ≤ roughRight)
    (hCharge : 0 ≤ charge) (hAllowance : 0 < allowance)
    (hLeft : ∀ J : ℕ, 0 < J → leftMass J ≤ leftBudget / (J : ℝ))
    (hRight : ∀ J : ℕ, 0 < J → rightMass J ≤ rightBudget / (J : ℝ)) :
    ∃ J : ℕ, 0 < J ∧ charge * (leftMass J * roughRight + roughLeft * rightMass J) < allowance := by
  let K := charge * (leftBudget * roughRight + roughLeft * rightBudget)
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 0 (K / allowance))
  have hJr : (0 : ℝ) < J := (le_max_left ..).trans_lt hJ
  have hJ₀ : 0 < J := Nat.cast_pos.mp hJr
  refine ⟨J, hJ₀, ?_⟩
  calc
    _ ≤ charge * ((leftBudget / (J : ℝ)) * roughRight + roughLeft * (rightBudget / (J : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (hLeft J hJ₀) hRoughRight)
          (mul_le_mul_of_nonneg_left (hRight J hJ₀) hRoughLeft)) hCharge
    _ = K / (J : ℝ) := by dsimp only [K]; ring
    _ < allowance := (div_lt_iff₀ hJr).mpr (by
      have h := (div_lt_iff₀ hAllowance).mp ((le_max_right ..).trans_lt hJ)
      simpa only [mul_comm] using h)

/-- Changing both factors of the row costs at most twice its coefficient-weighted
absolute bound times the mass of one marked coordinate and one rough coordinate. -/
theorem guardedTensorMean_lower {ι : Type*} [Fintype ι]
    (coefficient leftBound rightBound leftMean rightMean clippedLeft clippedRight : ι → ℝ)
    {roughLeft roughRight markedLeft markedRight margin allowance guard : ℝ}
    (hLeft : ∀ i, |leftMean i| ≤ leftBound i * roughLeft)
    (hNewRight : ∀ i, |clippedRight i| ≤ rightBound i * roughRight)
    (hLeftError : ∀ i, |clippedLeft i - leftMean i| ≤ 2 * leftBound i * markedLeft)
    (hRightError : ∀ i, |clippedRight i - rightMean i| ≤ 2 * rightBound i * markedRight)
    (hPrice : (2 * (∑ i, |coefficient i| * (leftBound i * rightBound i)) + guard) *
      (markedLeft * roughRight + roughLeft * markedRight) ≤ allowance)
    (hNet : margin ≤ (∑ i, coefficient i * (leftMean i * rightMean i)) - allowance) :
    margin ≤ (∑ i, coefficient i * (clippedLeft i * clippedRight i)) -
      guard * (markedLeft * roughRight + roughLeft * markedRight) := by
  let mass := markedLeft * roughRight + roughLeft * markedRight
  let budget := ∑ i, |coefficient i| * (leftBound i * rightBound i)
  have hProduct (i : ι) :
      |clippedLeft i * clippedRight i - leftMean i * rightMean i| ≤
        2 * (leftBound i * rightBound i) * mass := by
    have hExpand : clippedLeft i * clippedRight i - leftMean i * rightMean i =
        (clippedLeft i - leftMean i) * clippedRight i +
          leftMean i * (clippedRight i - rightMean i) := by ring
    rw [hExpand]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ (2 * leftBound i * markedLeft) * (rightBound i * roughRight) +
          (leftBound i * roughLeft) * (2 * rightBound i * markedRight) :=
        add_le_add
          (mul_le_mul (hLeftError i) (hNewRight i) (abs_nonneg _)
            ((abs_nonneg _).trans (hLeftError i)))
          (mul_le_mul (hLeft i) (hRightError i) (abs_nonneg _)
            ((abs_nonneg _).trans (hLeft i)))
      _ = _ := by dsimp [mass]; ring
  have hLoss : (∑ i, coefficient i * (leftMean i * rightMean i)) -
      (∑ i, coefficient i * (clippedLeft i * clippedRight i)) ≤ 2 * budget * mass := by
    dsimp only [budget]
    rw [← sum_sub_distrib, mul_sum, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub]
    calc
      _ ≤ |coefficient i * (leftMean i * rightMean i - clippedLeft i * clippedRight i)| :=
        le_abs_self _
      _ = |coefficient i| * |clippedLeft i * clippedRight i - leftMean i * rightMean i| := by
        rw [abs_mul, abs_sub_comm]
      _ ≤ |coefficient i| * (2 * (leftBound i * rightBound i) * mass) :=
        mul_le_mul_of_nonneg_left (hProduct i) (abs_nonneg _)
      _ = _ := by ring
  change (2 * budget + guard) * mass ≤ allowance at hPrice
  change margin ≤ (∑ i, coefficient i * (clippedLeft i * clippedRight i)) - guard * mass
  rw [add_mul] at hPrice
  linarith only [hLoss, hPrice, hNet]

/-- A positive signed model margin survives all row errors on the closed quarter. -/
theorem signed_model_sum_lower {ι : Type*} [Fintype ι] (coefficient ideal value : ι → ℝ)
    {X singular overlap margin : ℝ} (hX : 0 ≤ X) (hSingular : 1 ≤ singular)
    (hOverlap : X / 6 ≤ overlap) (hMargin : 0 < margin) (hNet : margin ≤ ∑ i, coefficient i * ideal i)
    (hError : ∀ i, let η := margin / (40 * ((∑ j, |coefficient j|) + 1))
      |value i - singular * (ideal i * overlap)| ≤ singular * (η * X) + η * X) :
    margin / 10 * X ≤ ∑ i, coefficient i * value i := by
  let total := ∑ i, |coefficient i|
  let η := margin / (40 * (total + 1))
  have htotal : 0 ≤ total := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hη : 0 < η := by positivity
  have hBudget : 2 * η * total ≤ margin / 20 := by
    calc
      _ ≤ 2 * η * (total + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        have hz : total + 1 ≠ 0 := by positivity
        dsimp only [η]
        field_simp [hz]
        <;> ring
  have hS₀ := zero_le_one.trans hSingular
  have hU₀ : 0 ≤ overlap := (div_nonneg hX (by norm_num)).trans hOverlap
  have hTerm (i : ι) : |value i - singular * (ideal i * overlap)| ≤ singular * (2 * η * X) := by
    refine (hError i).trans ?_
    have h := mul_le_mul_of_nonneg_right hSingular (mul_nonneg hη.le hX)
    linarith only [h, show singular * (2 * η * X) = 2 * (singular * (η * X)) by ring]
  have hLoss : |(∑ i, coefficient i * value i) - singular * ((∑ i, coefficient i * ideal i) * overlap)| ≤
      total * (singular * (2 * η * X)) := by
    have h : singular * ((∑ i, coefficient i * ideal i) * overlap) =
        ∑ i, coefficient i * (singular * (ideal i * overlap)) := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [h, ← sum_sub_distrib, show total = ∑ i, |coefficient i| from rfl, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hTerm i) (abs_nonneg _)
  have hModel : singular * (margin * (X / 6)) ≤ singular * ((∑ i, coefficient i * ideal i) * overlap) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hOverlap hMargin.le).trans (mul_le_mul_of_nonneg_right hNet hU₀)) hS₀
  have hScaledLoss : total * (singular * (2 * η * X)) ≤ singular * (margin / 20 * X) := by
    rw [show total * (singular * (2 * η * X)) = singular * ((2 * η * total) * X) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBudget hX) hS₀
  have hsigned := neg_abs_le ((∑ i, coefficient i * value i) - singular * ((∑ i, coefficient i * ideal i) * overlap))
  have hcredit := mul_le_mul_of_nonneg_right hSingular (mul_nonneg hMargin.le hX)
  nlinarith only [hsigned, hLoss, hModel, hScaledLoss, hcredit, mul_nonneg hMargin.le hX]

#print axioms guardedTensorMean_lower
#print axioms exists_guarded_boundary_mesh
#print axioms signed_model_sum_lower

end GoldbachT12.B1
