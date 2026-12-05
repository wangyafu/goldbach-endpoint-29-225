import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Nondecreasing weak compositions, enumerated without generating permutations. -/

open scoped BigOperators

namespace GoldbachT12.T12

def orderedCompositions : (k total lower : ℕ) → List (Fin k → ℕ)
  | 0, total, _ => if total = 0 then [Fin.elim0] else []
  | k+1, total, lower => (List.range (total+1)).flatMap (fun a ↦
      if lower ≤ a ∧ k*a ≤ total-a then
        (orderedCompositions k (total-a) a).map (Fin.cons a)
      else [])

private theorem monotone_cons_nat {k a : ℕ} {b : Fin k → ℕ} :
    Monotone (Fin.cons a b) ↔ (∀ i, a ≤ b i) ∧ Monotone b := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (Fin.zero_le i.succ),fun i j hij ↦ h (Fin.succ_le_succ_iff.mpr hij)⟩
  · rintro ⟨h₀,hb⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact h₀ j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_le_of_gt (Fin.succ_pos i) hij).elim
      | succ j => exact hb (Fin.succ_le_succ_iff.mp hij)

theorem mem_orderedCompositions {k total lower : ℕ} {b : Fin k → ℕ} :
    b ∈ orderedCompositions k total lower ↔ (∑ i, b i = total) ∧ Monotone b ∧ ∀ i, lower ≤ b i := by
  induction k generalizing total lower with
  | zero =>
    have hmono : Monotone b := fun {i} ↦ Fin.elim0 i
    have hb : b = Fin.elim0 := by funext i; exact Fin.elim0 i
    have hall : ∀ i, lower ≤ b i := fun i ↦ Fin.elim0 i
    constructor
    · intro h
      have ht : total = 0 := by by_contra hn; simp [orderedCompositions,hn] at h
      exact ⟨by simp [ht],hmono,hall⟩
    · rintro ⟨hs,_,_⟩
      have ht : total = 0 := by simpa [eq_comm] using hs
      simp [orderedCompositions,ht,hb]
  | succ k ih =>
    rw [orderedCompositions,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hb⟩
      have ha' := Nat.le_of_lt_succ (List.mem_range.mp ha)
      split at hb
      · rename_i hbound
        obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hb
        obtain ⟨hs,hm,hl⟩ := ih.mp htail
        refine ⟨?_,monotone_cons_nat.mpr ⟨hl,hm⟩,fun i ↦ ?_⟩
        · simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hs] using Nat.add_sub_of_le ha'
        · exact Fin.cases hbound.1 (fun j ↦ hbound.1.trans (hl j)) i
      · exact (List.not_mem_nil hb).elim
    · rintro ⟨hs,hm,hl⟩
      let a := b 0
      let tail (i : Fin k) := b i.succ
      have ht : ∑ i, tail i = total-a := by
        rw [Fin.sum_univ_succ] at hs
        dsimp only [tail,a]
        omega
      have ha : a ≤ total := by rw [Fin.sum_univ_succ] at hs; dsimp only [a]; omega
      have htail (i : Fin k) : a ≤ tail i := hm (Fin.zero_le i.succ)
      have hs' : k*a ≤ ∑ i, tail i := by
        have ht' : (∑ _i : Fin k, a) ≤ ∑ i, tail i := Finset.sum_le_sum (fun i _ ↦ htail i)
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using ht'
      have hbound : lower ≤ a ∧ k*a ≤ total-a := ⟨hl 0,hs'.trans_eq ht⟩
      refine ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le ha),?_⟩
      rw [if_pos hbound]
      exact List.mem_map.mpr ⟨tail,ih.mpr ⟨ht,(fun i j hij ↦ hm (Fin.succ_le_succ_iff.mpr hij)),htail⟩,
        Fin.cons_self_tail b⟩

#print axioms mem_orderedCompositions

end GoldbachT12.T12
