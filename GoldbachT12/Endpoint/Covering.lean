import GoldbachT12.Endpoint.Targets
import GoldbachT12.L16.StoppingBudgets
import Mathlib.Algebra.Field.GeomSum

/-! The four-window covering and the classical dyadic exception count. -/

open scoped BigOperators
open Filter

namespace GoldbachT12.Endpoint

noncomputable section

theorem retain_quarter {X : ℕ} {b : ℝ} {A : Finset ℤ} (hA : A ⊆ fewSums X b) :
    ∃ j : Fin 4, A.card ≤ 4*(A ∩ sumQuarter X b j).card := by
  classical
  let piece (j : Fin 4) := A ∩ sumQuarter X b j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 4 ↦ (piece j).card) Finset.univ_nonempty
  refine ⟨j,?_⟩
  have hs : A ⊆ Finset.univ.biUnion piece := by
    intro n hn
    obtain ⟨i,hi⟩ := sumQuarters_cover (hA hn)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hn,hi⟩⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  exact (Finset.sum_le_sum hj).trans_eq (by simp [piece])

theorem sum_energy_extend {X k : ℕ} {b C t : ℝ} (hL : 16 ≤ logScale X)
    {A : Finset ℤ} (hA : A ⊆ fewSums X b) (hAne : A.Nonempty)
    (h : ∀ j : Fin 4, ∀ B : Finset ℤ, B ⊆ sumQuarter X b j → B.Nonempty →
      (B.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C-10*(k:ℝ)) ≤ (additiveEnergy k B:ℝ)) :
      (A.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C-11*(k:ℝ)) ≤ (additiveEnergy k A:ℝ) := by
  obtain ⟨j,hj⟩ := retain_quarter hA
  let B := A ∩ sumQuarter X b j
  have hj' : (A.card:ℝ) ≤ 4*(B.card:ℝ) := by exact_mod_cast hj
  have hB : B.Nonempty := Finset.card_pos.mp (by
    have hA' := Finset.card_pos.mpr hAne
    change A.card ≤ 4*B.card at hj
    omega)
  let L := logScale X
  have hLp : 0 < L := by linarith
  have hpow : (A.card:ℝ)^(2*k) ≤ (B.card:ℝ)^(2*k)*L^k := by
    calc
      _ ≤ (4*(B.card:ℝ))^(2*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hj' _
      _ = (B.card:ℝ)^(2*k)*(16:ℝ)^k := by
        rw [mul_pow, mul_comm, pow_mul (4:ℝ) 2 k]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL _) (by positivity)
  have hBenergy := h j B Finset.inter_subset_right hB
  refine le_trans ?_ (hBenergy.trans (by exact_mod_cast additiveEnergy_mono Finset.inter_subset_left k))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (X:ℝ)^(-t)))
    (by positivity : 0 ≤ L^(-C-11*(k:ℝ)))).trans_eq ?_
  calc
    _ = (B.card:ℝ)^(2*k)*(X:ℝ)^(-t)*(L^k*L^(-C-11*(k:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_natCast L k, ← Real.rpow_add hLp]; congr 2; ring

theorem local_count_of_energy (S : Finset ℤ) {X : ℕ} (hX : 0 < X) (C t : ℝ)
    (h : S.Nonempty → (S.card:ℝ)^2*(X:ℝ)^(-t)*logScale X^(-C) ≤ (additiveEnergy 1 S:ℝ)) :
    (S.card:ℝ) ≤ (X:ℝ)^t*logScale X^C := by
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hL := zero_lt_one.trans_le (logScale_one_le hX)
  have hM : 0 < (X:ℝ)^(-t)*logScale X^(-C) := by positivity
  refine (energy_count_bound S hM (fun hs ↦ by simpa only [mul_assoc] using h hs)).trans_eq ?_
  rw [Real.rpow_neg hp.le, Real.rpow_neg hL.le, mul_inv, inv_inv, inv_inv]

theorem classicalExceptions_dyadic {b C t M : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (ht : 0 < t) (hM : 0 ≤ M)
    (h : ∀ᶠ X : ℕ in atTop, ((fewSums X b).card:ℝ) ≤ M*(X:ℝ)^t*logScale X^C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ((classicalExceptions X).card:ℝ) ≤ D*(X:ℝ)^t*logScale X^C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let q := (2:ℝ)^t
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ht
  let D := (2*N:ℝ)+M*(q/(q-1))+1
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  let J := Nat.log 2 X
  let U := (Finset.range (J+1)).filter (fun j ↦ N ≤ (2:ℕ)^j)
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hL1 := logScale_one_le hX
  have hZ : classicalExceptions X ⊆ (Finset.range (2*N)).map natEmbedding ∪ U.biUnion (fun j ↦ fewSums (2^j) b) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨hv,hve,hv0⟩ := Finset.mem_filter.mp hv
    have hvXp := (Finset.mem_Icc.mp hv).2
    by_cases hvN : v < 2*N
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,Finset.mem_range.mpr hvN,rfl⟩)
    · apply Finset.mem_union_right
      let j := Nat.log 2 v
      let Y := (2:ℕ)^j
      have hvpos : 0 < v := by have := (Finset.mem_Icc.mp hv).1; omega
      have hY := L16.dyadicScale_bounds hvpos
      have hvY : v < 2*Y := hY.2
      have hYN : N ≤ Y := by omega
      have hj : j ≤ J := Nat.log_monotone hvXp
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hYN⟩,
        Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hY.1,hY.2.le⟩,hve,?_⟩,rfl⟩⟩
      rw [hv0, Nat.cast_zero]
      positivity
  have hcard : ((classicalExceptions X).card:ℝ) ≤ (2*N:ℝ)+∑ j ∈ U, ((fewSums (2^j) b).card:ℝ) := by
    have hh := (Finset.card_le_card hZ).trans (Finset.card_union_le _ _)
    have hp := Nat.add_le_add_left (Finset.card_biUnion_le (s := U) (t := fun j ↦ fewSums (2^j) b))
      ((Finset.range (2*N)).map natEmbedding).card
    exact_mod_cast (by simpa only [Finset.card_map, Finset.card_range] using hh.trans hp)
  have hsum : (∑ j ∈ U, ((fewSums (2^j) b).card:ℝ)) ≤ M*logScale X^C*(q/(q-1)*(X:ℝ)^t) := by
    calc
      _ ≤ ∑ j ∈ U, M*logScale X^C*q^j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' := Finset.mem_filter.mp hj
        have hYX : (2:ℕ)^j ≤ X := Nat.pow_le_of_le_log (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'.1))
        have hYp : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
        have hLc : logScale (((2:ℕ)^j:ℕ):ℝ) ≤ logScale X := by
          unfold logScale
          exact add_le_add_right (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
            (by exact_mod_cast hYX) (by norm_num))) 1
        have hqt : (((2:ℕ)^j:ℕ):ℝ)^t = q^j := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
            ← Real.rpow_natCast q j, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2), mul_comm (j:ℝ)]
        calc
          _ ≤ M*(((2:ℕ)^j:ℕ):ℝ)^t*logScale (((2:ℕ)^j:ℕ):ℝ)^C := hN _ hj'.2
          _ ≤ _ := by
            rw [hqt, mul_right_comm]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (zero_le_one.trans (logScale_one_le hYp)) hLc hC) hM) (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans ?_
        rw [geom_sum_eq (ne_of_gt hq)]
        have hp : q^J ≤ (X:ℝ)^t := by
          unfold q
          rw [← Real.rpow_natCast _ J, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2), mul_comm t,
            Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0)) ht.le
        have hq0 := zero_lt_one.trans hq
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sub_pos.mpr hq), pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_right hp hq0.le]
  refine hcard.trans ((add_le_add_right hsum _).trans ?_)
  have he : 1 ≤ (X:ℝ)^t * logScale X^C := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast hX) ht.le) (Real.one_le_rpow hL1 hC)
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (2*N:ℝ) by positivity)
  dsimp only [D]
  nlinarith only [hh,he]

#print axioms retain_quarter
#print axioms sum_energy_extend
#print axioms local_count_of_energy
#print axioms classicalExceptions_dyadic

end
end GoldbachT12.Endpoint
