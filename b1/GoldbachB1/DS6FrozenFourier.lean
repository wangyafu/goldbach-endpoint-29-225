import GoldbachB1.DS6PairedFreezing
import GoldbachB1.PairedFreeFourier
import Goldbach.DoubleSieve6PiecesBare

/-! Reassemble the paired free weight from the exact output mesh and the
upstream rectangle keys. -/

open Finset Goldbach Goldbach.DS6 Goldbach.DS6.Pieces
open scoped Classical

namespace GoldbachT12.B1

open L16 L22

noncomputable section

theorem pairedFreeWeightAt_mesh {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (g : Grid) (D : Table) {X : ℕ} (hX : 3 ≤ X) (Z n : ℕ) (z H : ℝ) :
    pairedFreeWeightAt g D (I X) X Z z H (M.reference X n) n =
      ∑ j : Fin (M.count X), pairedFreeWeightAt g D (M.ends X j) X Z z H (M.ends X j).1 n := by
  by_cases hOut : outputTest (I X) n
  · obtain ⟨j, hj, huniq⟩ := (M.cover X hX n).mp hOut.2
    rw [sum_eq_single_of_mem j (mem_univ j), M.reference_eq hX j hOut.2 hj]
    · simp only [pairedFreeWeightAt, if_pos hOut, if_pos (show outputTest (M.ends X j) n from ⟨hOut.1, hj⟩)]
    · intro j' _ hne
      exact if_neg fun h ↦ hne (huniq j' h.2)
  · rw [pairedFreeWeightAt, if_neg hOut]
    symm
    refine sum_eq_zero fun j _ ↦ if_neg fun hj ↦ hOut ?_
    obtain ⟨hlo, hhi, _⟩ := M.bounds X hX j
    exact ⟨hj.1, hlo.trans_lt hj.2.1, hj.2.2.trans hhi⟩

def frozenPairedTerm (g : Grid) (key : ℕ × ℕ × ℕ) (X Z a b q u v : ℕ) (out : ℝ × ℝ) : Prop :=
  q.Prime ∧ Z ≤ q ∧ primeTest g key.1 out.1 q ∧ sideTest g key.2.1 out.1 (a * u) ∧
    sideTest g key.2.2 out.1 (b * v) ∧
    (↑(q * (a * u) * (b * v)) : ℝ) ∈ Set.Ioc out.1 out.2 ∧ q * (a * u) * (b * v) ≤ X

def frozenPairedCoefficient (D : Table) (key : ℕ × ℕ × ℕ) (X a b : ℕ) (z H : ℝ) : ℂ :=
  ((Real.log (x X) / D.scale * rectangleCoeff D key : ℝ) : ℂ) *
    (singlePrefixFactor z H a * singlePrefixFactor z H b)

theorem pairedFreeWeightAt_cut_fourier (g : Grid) (D : Table) (out : ℝ × ℝ) (hlo : 1 < out.1)
    (X Z : ℕ) (z H α : ℝ) :
    finiteTransform X (pairedFreeWeightAt g D out X Z z H out.1) (α : Torus) =
      ∑ a ∈ prefixIndices z H X, ∑ b ∈ prefixIndices z H X,
        ∑ key ∈ rectangleKeys g, ∑ q ∈ Icc 1 X, ∑ u ∈ Icc 1 X, ∑ v ∈ Icc 1 X,
          if frozenPairedTerm g key X Z a b q u v out then
            frozenPairedCoefficient D key X a b z H * Goldbach.e ((q * (a * u) * (b * v) : ℕ) * α) else 0 := by
  let C (q u v : ℕ) : ℂ := if q.Prime ∧ Z ≤ q ∧ outputTest out (q * u * v : ℕ) then
    ((Real.log (x X) / D.scale * pairedColumn g D out.1 q u v : ℝ) : ℂ) else 0
  calc
    _ = finiteTransform X (fun n ↦ ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors,
      C q u (n / q / u) * ((productSieve z H u : ℂ) * (productSieve z H (n / q / u) : ℂ))) (α : Torus) := by
      simp only [finiteTransform]
      refine sum_congr rfl fun n _ ↦ congrArg (fun w ↦ w * phase (n : ℤ) (α : Torus)) ?_
      have hprimes : n.divisors.filter Nat.Prime = n.primeFactors := by
        ext q
        simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, and_comm]
      have hn (q u : ℕ) (hq : q ∈ n.divisors) (hu : u ∈ (n / q).divisors) : q * u * (n / q / u) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)]
      unfold pairedFreeWeightAt
      by_cases hout : outputTest out n
      · rw [if_pos hout, ← hprimes, sum_filter]
        refine sum_congr rfl fun q hq ↦ ?_
        by_cases hp : q.Prime
        · rw [if_pos hp]
          refine sum_congr rfl fun u hu ↦ ?_
          by_cases hz : Z ≤ q <;>
            simp only [C, hn q u hq hu, hout, hp, hz, true_and, and_true, false_and, and_false,
              if_true, if_false, zero_mul]
        · rw [if_neg hp]
          symm
          exact sum_eq_zero fun u _ ↦ by simp [C, hp]
      · rw [if_neg hout]
        symm
        exact sum_eq_zero fun q hq ↦ sum_eq_zero fun u hu ↦ by
          simp only [C, hn q u hq hu, hout, and_false, if_false, zero_mul]
    _ = _ := by
      rw [finiteTransform_pairedSieve_reindex]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      let F (key : ℕ × ℕ × ℕ) (m : ℕ × ℕ × ℕ) := if frozenPairedTerm g key X Z a b m.1 m.2.1 m.2.2 out then
        frozenPairedCoefficient D key X a b z H * Goldbach.e ((m.1 * (a * m.2.1) * (b * m.2.2) : ℕ) * α) else 0
      let s := Icc 1 X
      calc
        _ = ∑ q ∈ s, ∑ u ∈ s, ∑ v ∈ s, ∑ key ∈ rectangleKeys g, F key (q,u,v) := by
          refine sum_congr rfl fun q _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
          let n := q * (a * u) * (b * v)
          by_cases h : n ≤ X ∧ q.Prime ∧ Z ≤ q ∧ (n : ℝ) ∈ Set.Ioc out.1 out.2
          · have hout : outputTest out n := ⟨hlo.trans h.2.2.2.1, h.2.2.2⟩
            simp only [C, ← show n = q * (a * u) * (b * v) from rfl, h.1, h.2.1, h.2.2.1, hout,
              and_self, if_true]
            rw [pairedColumn_eq_rectangles]
            simp only [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul]
            refine sum_congr rfl fun k _ ↦ ?_
            let valid := primeTest g k.1 out.1 q ∧ sideTest g k.2.1 out.1 (a * u) ∧
              sideTest g k.2.2 out.1 (b * v)
            have hterm : frozenPairedTerm g k X Z a b q u v out ↔ valid := by
              constructor
              · intro hk
                exact ⟨hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1⟩
              · intro hk
                exact ⟨h.2.1, h.2.2.1, hk.1, hk.2.1, hk.2.2, h.2.2.2, h.1⟩
            by_cases hk : primeTest g k.1 out.1 q ∧ sideTest g k.2.1 out.1 (a * u) ∧
                sideTest g k.2.2 out.1 (b * v)
            · simp only [if_pos hk, F, if_pos (hterm.mpr hk), frozenPairedCoefficient, Complex.ofReal_mul]
              rfl
            · simp only [if_neg hk, F, if_neg (fun hm ↦ hk (hterm.mp hm)), Complex.ofReal_zero, mul_zero, zero_mul]
          · have hz : (if n ≤ X then C q (a * u) (b * v) *
                (singlePrefixFactor z H a * singlePrefixFactor z H b) * Goldbach.e ((n : ℝ) * α) else 0) = 0 := by
              by_cases hn : n ≤ X
              · rw [if_pos hn, show C q (a * u) (b * v) = 0 from
                  if_neg (fun he ↦ h ⟨hn, he.1, he.2.1, he.2.2.2⟩), zero_mul, zero_mul]
              · exact if_neg hn
            change (if n ≤ X then _ else 0) = _
            rw [hz]
            symm
            exact sum_eq_zero fun k _ ↦ if_neg fun hk ↦ h ⟨hk.2.2.2.2.2.2, hk.1, hk.2.1, hk.2.2.2.2.2.1⟩
        _ = ∑ w ∈ s ×ˢ s ×ˢ s, ∑ key ∈ rectangleKeys g, F key w := by simp only [sum_product]
        _ = ∑ key ∈ rectangleKeys g, ∑ w ∈ s ×ˢ s ×ˢ s, F key w := sum_comm
        _ = _ := by simp only [sum_product]; rfl

#print axioms pairedFreeWeightAt_mesh
#print axioms pairedFreeWeightAt_cut_fourier

end

end GoldbachT12.B1
