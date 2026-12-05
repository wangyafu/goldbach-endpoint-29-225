import GoldbachB1.PrefixSpectrumPower
import Goldbach.DoubleSieve5PiecesGeometry
import Goldbach.DoubleSieve6PiecesGrid

/-! A frozen two-prefix atom as an upstream box at the undilated scale. -/

open Finset Goldbach Goldbach.DS5Plan Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

noncomputable section

def ds6PrefixBox (X a b : ℕ) (sizes : ℝ × ℝ × ℝ)
    (P U V out : ℝ × ℝ) : TwoSmoothBox where
  short := sizes.1
  left := sizes.2.1
  right := sizes.2.2
  nCut := Set.Ioc P.1 P.2
  vCut := Set.Ioc (U.1 / a) (U.2 / a)
  wCut := Set.Ioc (V.1 / b) (V.2 / b)
  productCut := Set.Ioc (out.1 / ((a * b : ℕ) : ℝ)) (min out.2 (x X) / ((a * b : ℕ) : ℝ))
  leftLog := false
  rightLog := false
  c q := if q.Prime ∧ (q : ℝ) ∈ Set.Ioc P.1 P.2 then 1 else 0

theorem ds6PrefixBox_family {Y : ℕ} (hY : 3 ≤ Y) (X a b : ℕ) (sizes : ℝ × ℝ × ℝ)
    (hs : 1 ≤ sizes.1) (P U V out : ℝ × ℝ) : ds6PrefixBox X a b sizes P U V out ∈ primeBoxes Y := by
  refine ⟨hs, 1, P.1, P.2, 1, le_rfl, ?_, ?_⟩
  · simpa using SieveRangePieces.one_le_L hY
  · intro n
    simp [ds6PrefixBox, Set.mem_Ioc]

theorem ds6PrefixBox_geometry {X a b q u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hmX : a * b ≤ X)
    (sizes : ℝ × ℝ × ℝ) (hs : 1 ≤ sizes.1) (hu : 1 ≤ sizes.2.1) (hv : 1 ≤ sizes.2.2)
    (P U V out : ℝ × ℝ) (hlo : x X / 4 ≤ out.1)
    (hq : q ∈ dyad (prefixScale X (a * b)) sizes.1)
    (hU : u ∈ dyad (prefixScale X (a * b)) sizes.2.1)
    (hV : v ∈ dyad (prefixScale X (a * b)) sizes.2.2)
    (hprod : (↑(q * (a * u) * (b * v)) : ℝ) ∈ Set.Ioc out.1 out.2)
    (hcap : q * (a * u) * (b * v) ≤ X) :
    FixedBox (prefixScale X (a * b)) (ds6PrefixBox X a b sizes P U V out) 64 := by
  let m := a * b
  let Y' := prefixScale X m
  have hm : 0 < m := Nat.mul_pos ha hb
  have hX := hm.trans_le hmX
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk := prefixScale_product_interval hX hm hmX hlo (show min out.2 (x X) ≤ 2 * (X : ℝ) from
    (min_le_right _ _).trans (by unfold x; linarith [Nat.cast_nonneg (α := ℝ) X]))
  have he : m * (q * u * v) = q * (a * u) * (b * v) := by dsimp only [m]; ac_rfl
  have hcover : X ≤ m * Y' := prefixScale_cover hX hm
  have hYcap : q * u * v ≤ Y' := (Nat.le_of_mul_le_mul_left
    ((he.trans_le hcap).trans hcover) hm)
  have hprod' : out.1 / (m : ℝ) ≤ (↑(q * u * v) : ℝ) := by
    apply (div_le_iff₀ hm₀).mpr
    rw [mul_comm, ← Nat.cast_mul, he]
    exact hprod.1.le
  have hY' : Y' ≤ Y Y' := Nat.le_mul_of_pos_left Y' (by decide : (0 : ℕ) < 2)
  exact DS5Pieces.fixedBox_of_witness _ hs hu hv hq hU hV (hk.1.trans hprod')
    (hYcap.trans hY') ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨_, _, hk.1, hk.2, rfl⟩

theorem ds6PrefixBox_sum {X a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hX : 0 < X)
    (sizes : ℝ × ℝ × ℝ) (P U V out : ℝ × ℝ) (α : ℝ) :
    boxSum (prefixScale X (a * b)) (ds6PrefixBox X a b sizes P U V out) (((a * b : ℕ) : ℝ) * α) =
      ∑ q ∈ dyad (prefixScale X (a * b)) sizes.1, ∑ u ∈ dyad (prefixScale X (a * b)) sizes.2.1,
        ∑ v ∈ dyad (prefixScale X (a * b)) sizes.2.2,
          if q.Prime ∧ (q : ℝ) ∈ Set.Ioc P.1 P.2 ∧ (↑(a * u) : ℝ) ∈ Set.Ioc U.1 U.2 ∧
            (↑(b * v) : ℝ) ∈ Set.Ioc V.1 V.2 ∧
            (↑(q * (a * u) * (b * v)) : ℝ) ∈ Set.Ioc out.1 out.2 ∧ q * (a * u) * (b * v) ≤ X then
            Goldbach.e ((↑(q * (a * u) * (b * v)) : ℝ) * α)
          else 0 := by
  let m := a * b
  let Y' := prefixScale X m
  have hm : 0 < m := Nat.mul_pos ha hb
  have hma : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hmb : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hmm : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcover : X ≤ m * Y' := prefixScale_cover hX hm
  unfold boxSum boxSumWith
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  let n := q * (a * u) * (b * v)
  have he : m * (q * u * v) = n := by dsimp only [m, n]; ac_rfl
  have hcap (h : n ≤ X) : q * u * v ≤ Y Y' := by
    exact (Nat.le_of_mul_le_mul_left ((he.trans_le h).trans hcover) hm).trans (by unfold Y; omega)
  have hleft : (u : ℝ) ∈ Set.Ioc (U.1 / a) (U.2 / a) ↔ (↑(a * u) : ℝ) ∈ Set.Ioc U.1 U.2 := by
    simp only [Set.mem_Ioc, div_lt_iff₀ hma, le_div_iff₀ hma, Nat.cast_mul, mul_comm (u : ℝ)]
  have hright : (v : ℝ) ∈ Set.Ioc (V.1 / b) (V.2 / b) ↔ (↑(b * v) : ℝ) ∈ Set.Ioc V.1 V.2 := by
    simp only [Set.mem_Ioc, div_lt_iff₀ hmb, le_div_iff₀ hmb, Nat.cast_mul, mul_comm (v : ℝ)]
  have hprod : (↑(q * u * v) : ℝ) ∈ Set.Ioc (out.1 / m) (min out.2 (x X) / m) ↔
      (n : ℝ) ∈ Set.Ioc out.1 out.2 ∧ n ≤ X := by
    simp only [Set.mem_Ioc, div_lt_iff₀ hmm, le_div_iff₀ hmm, mul_comm (↑(q * u * v) : ℝ),
      ← Nat.cast_mul, he, le_min_iff, x, Nat.cast_le, and_assoc]
  have he' : (↑(q * u * v) : ℝ) * ((m : ℝ) * α) = (n : ℝ) * α := by
    rw [← mul_assoc, mul_comm _ (m : ℝ), ← Nat.cast_mul, he]
  let box := ds6PrefixBox X a b sizes P U V out
  have hphysical : (q : ℝ) ∈ box.nCut ∧ (u : ℝ) ∈ box.vCut ∧ (v : ℝ) ∈ box.wCut ∧
      (↑(q * u * v) : ℝ) ∈ box.productCut ∧ q * u * v ≤ Y Y' ∧ True ↔
      (q : ℝ) ∈ Set.Ioc P.1 P.2 ∧ (↑(a * u) : ℝ) ∈ Set.Ioc U.1 U.2 ∧
      (↑(b * v) : ℝ) ∈ Set.Ioc V.1 V.2 ∧ (n : ℝ) ∈ Set.Ioc out.1 out.2 ∧ n ≤ X := by
    change (q : ℝ) ∈ Set.Ioc P.1 P.2 ∧ (u : ℝ) ∈ Set.Ioc (U.1 / a) (U.2 / a) ∧
      (v : ℝ) ∈ Set.Ioc (V.1 / b) (V.2 / b) ∧
      (↑(q * u * v) : ℝ) ∈ Set.Ioc (out.1 / m) (min out.2 (x X) / m) ∧ q * u * v ≤ Y Y' ∧ True ↔ _
    rw [hleft, hright, hprod]
    exact ⟨fun ⟨hp, hu, hv, ⟨hout, hn⟩, _, _⟩ ↦ ⟨hp, hu, hv, hout, hn⟩,
      fun ⟨hp, hu, hv, hout, hn⟩ ↦ ⟨hp, hu, hv, ⟨hout, hn⟩, hcap hn, trivial⟩⟩
  split
  · rename_i hbox
    have hsupport := hphysical.mp hbox
    split
    · rename_i h
      have hq : q.Prime := h.1
      have hp : (q : ℝ) ∈ Set.Ioc P.1 P.2 := hsupport.1
      simp only [ds6PrefixBox, hq, hp, true_and, if_true, smooth, Bool.false_eq_true, if_false, one_mul]
      exact congrArg Goldbach.e he'
    · rename_i h
      have hq : ¬q.Prime := fun hq ↦ h ⟨hq, hsupport⟩
      simp only [ds6PrefixBox, hq, false_and, if_false, zero_mul]
  · rename_i hbox
    split
    · rename_i h
      exact (hbox (hphysical.mpr h.2)).elim
    · rfl

#print axioms ds6PrefixBox_family
#print axioms ds6PrefixBox_geometry
#print axioms ds6PrefixBox_sum

end

end GoldbachT12.B1
