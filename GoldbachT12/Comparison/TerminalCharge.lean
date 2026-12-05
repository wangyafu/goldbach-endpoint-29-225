import GoldbachT12.Comparison.Residuals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Finite layer charging for residuals on a common integer grid. -/

open scoped BigOperators

namespace GoldbachT12.T12

noncomputable section

variable {α : Type*}

def layerIndicator (r : α → ℕ) (s : ℕ) (x : α) : ℝ := if s < r x then 1 else 0

theorem layer_sum (r : α → ℕ) {H : ℕ} (x : α) (hx : r x ≤ H) :
    ∑ s ∈ Finset.range H, layerIndicator r s x = (r x : ℝ) := by
  have h : ((Finset.range H).filter (· < r x)) = Finset.range (r x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hj ↦ ⟨hj.trans_le hx,hj⟩⟩
  simp only [layerIndicator]
  rw [← Finset.sum_filter, h]
  simp

def chargeLayer (r l : α → ℕ) (a b : ℕ → ℝ) (s v : ℕ) (x y : α) : ℝ := by
  classical
  exact if a s ≤ b v then layerIndicator r s x else layerIndicator l v y

def terminalCharge (r l : α → ℕ) (a b : ℕ → ℝ) (H J : ℕ) (Q : ℝ) (x y : α) : ℝ :=
  (Q^2)⁻¹ * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J, chargeLayer r l a b s v x y

theorem product_le_terminalCharge (r l : α → ℕ) (a b : ℕ → ℝ) {H J : ℕ} {Q : ℝ}
    (hQ : Q ≠ 0) {x y : α} (hx : r x ≤ H) (hy : l y ≤ J) :
    (r x : ℝ)/Q * ((l y : ℝ)/Q) ≤ terminalCharge r l a b H J Q x y := by
  calc
    _ = (Q^2)⁻¹ * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J,
        layerIndicator r s x * layerIndicator l v y := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, layer_sum r x hx, layer_sum l y hy]
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
        (inv_nonneg.mpr (sq_nonneg _))
      unfold chargeLayer layerIndicator
      split <;> split <;> split <;> norm_num

variable [Fintype α]

def totalMass (w : α → ℝ) : ℝ := ∑ x, w x

def layerMass (w : α → ℝ) (r : α → ℕ) (s : ℕ) : ℝ := ∑ x, w x * layerIndicator r s x

def pairMean (w : α → ℝ) (K : α → α → ℝ) : ℝ := ∑ x, ∑ y, w x * w y * K x y

theorem pairMean_sum (w : α → ℝ) {ι : Type*} (I : Finset ι) (f : ι → α → α → ℝ) :
    pairMean w (fun x y ↦ ∑ i ∈ I, f i x y) = ∑ i ∈ I, pairMean w (f i) := by
  simp only [pairMean, Finset.mul_sum]
  calc
    _ = ∑ x : α, ∑ i ∈ I, ∑ y : α, w x * w y * f i x y :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pairMean_scale (w : α → ℝ) (C : ℝ) (f : α → α → ℝ) :
    pairMean w (fun x y ↦ C * f x y) = C * pairMean w f := by
  unfold pairMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem pairMean_add (w : α → ℝ) (f g : α → α → ℝ) :
    pairMean w (fun x y ↦ f x y + g x y) = pairMean w f + pairMean w g := by
  simp only [pairMean, mul_add, Finset.sum_add_distrib]

theorem pairMean_sub (w : α → ℝ) (f g : α → α → ℝ) :
    pairMean w (fun x y ↦ f x y - g x y) = pairMean w f - pairMean w g := by
  simp only [pairMean, mul_sub, Finset.sum_sub_distrib]

theorem pairMean_left (w : α → ℝ) (f : α → ℝ) :
    pairMean w (fun x _ ↦ f x) = (∑ x, w x * f x) * totalMass w := by
  unfold pairMean totalMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem pairMean_right (w : α → ℝ) (f : α → ℝ) :
    pairMean w (fun _ y ↦ f y) = totalMass w * (∑ y, w y * f y) := by
  unfold pairMean totalMass
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]; simp only [mul_assoc]

theorem chargeLayer_mean_le (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (r l : α → ℕ)
    (a b : ℕ → ℝ) {T : ℝ} (hT : totalMass w ≤ T)
    (s v : ℕ) (ha : layerMass w r s ≤ a s) (hb : layerMass w l v ≤ b v) :
    pairMean w (chargeLayer r l a b s v) ≤ T * min (a s) (b v) := by
  have hmass (r : α → ℕ) (j : ℕ) : 0 ≤ layerMass w r j := Finset.sum_nonneg fun x _ ↦ by
    apply mul_nonneg (hw x)
    unfold layerIndicator
    split <;> norm_num
  have hw₀ : 0 ≤ totalMass w := Finset.sum_nonneg (fun x _ ↦ hw x)
  by_cases h : a s ≤ b v
  · have hcharge : chargeLayer r l a b s v = fun x _ ↦ layerIndicator r s x := by
      funext x y
      simp only [chargeLayer, if_pos h]
    rw [hcharge, min_eq_left h, pairMean_left]
    rw [mul_comm T]
    exact mul_le_mul ha hT hw₀ ((hmass _ _).trans ha)
  · have hcharge : chargeLayer r l a b s v = fun _ y ↦ layerIndicator l v y := by
      funext x y
      simp only [chargeLayer, if_neg h]
    rw [hcharge, min_eq_right (le_of_not_ge h), pairMean_right]
    exact mul_le_mul hT hb (hmass _ _) (hw₀.trans hT)

theorem terminalCharge_mean_le (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (r l : α → ℕ)
    (a b : ℕ → ℝ) {T : ℝ} (hT : totalMass w ≤ T) (H J : ℕ) (Q : ℝ)
    (ha : ∀ s < H, layerMass w r s ≤ a s) (hb : ∀ v < J, layerMass w l v ≤ b v) :
    pairMean w (terminalCharge r l a b H J Q) ≤
      (Q^2)⁻¹ * (T * ∑ s ∈ Finset.range H, ∑ v ∈ Finset.range J, min (a s) (b v)) := by
  unfold terminalCharge
  rw [pairMean_scale, pairMean_sum]
  simp_rw [pairMean_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left (chargeLayer_mean_le w hw r l a b hT s v
      (ha s (Finset.mem_range.mp hs)) (hb v (Finset.mem_range.mp hv))) (inv_nonneg.mpr (sq_nonneg _))

#print axioms layer_sum
#print axioms product_le_terminalCharge
#print axioms chargeLayer_mean_le
#print axioms terminalCharge_mean_le

end
end GoldbachT12.T12
