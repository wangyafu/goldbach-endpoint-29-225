import GoldbachB1.DivisorLabels
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! A divisor has exactly one ordered label by its prime factors. -/

open Finset
open scoped Classical

namespace GoldbachT12.B1

open L16

def orderedPrimeLabels (k d : ℕ) (i : Fin k) : ℕ := d.primeFactorsList.getD i 1

theorem ofFn_orderedPrimeLabels {k d : ℕ} (h : d.primeFactorsList.length = k) :
    List.ofFn (orderedPrimeLabels k d) = d.primeFactorsList := by
  subst k
  calc
    _ = List.ofFn d.primeFactorsList.get := by
      congr 1
      funext i
      exact List.getD_eq_get d.primeFactorsList 1 i
    _ = _ := List.ofFn_get _

theorem orderedPrimeLabels_spec {k d : ℕ} (hd : 0 < d) (h : d.primeFactorsList.length = k) :
    orderedPrimeLabels k d ∈ factorLabels k d ∧ Monotone (orderedPrimeLabels k d) ∧
      ∀ i, Nat.Prime (orderedPrimeLabels k d i) := by
  have hfn := ofFn_orderedPrimeLabels h
  refine ⟨mem_factorLabels.mpr ⟨?_, Or.inl hd.ne'⟩, ?_, ?_⟩
  · rw [← List.prod_ofFn, hfn, Nat.prod_primeFactorsList hd.ne']
  · have hp := (Nat.primeFactorsList_sorted d).pairwise
    rw [← hfn, List.pairwise_ofFn] at hp
    exact monotone_iff_forall_lt.mpr hp
  · intro i
    apply Nat.prime_of_mem_primeFactorsList
    rw [← hfn]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem eq_orderedPrimeLabels_of_mem {k d : ℕ} {v : Fin k → ℕ} (hv : v ∈ factorLabels k d)
    (hord : Monotone v) (hp : ∀ i, Nat.Prime (v i)) :
    d.primeFactorsList.length = k ∧ v = orderedPrimeLabels k d := by
  have hprod : (List.ofFn v).prod = d := by rw [List.prod_ofFn, (mem_factorLabels.mp hv).1]
  have hperm := Nat.primeFactorsList_unique hprod (List.forall_mem_ofFn_iff.mpr hp)
  have hlist : List.ofFn v = d.primeFactorsList :=
    hperm.eq_of_pairwise' (List.pairwise_ofFn.mpr fun _ _ h ↦ hord h.le)
      (Nat.primeFactorsList_sorted d).pairwise
  have h : d.primeFactorsList.length = k := (congrArg List.length hlist.symm).trans List.length_ofFn
  exact ⟨h, List.ofFn_injective (hlist.trans (ofFn_orderedPrimeLabels h).symm)⟩

theorem sum_sorted_prime_factorLabels {R : Type*} [AddCommMonoid R] {k d : ℕ} (hd : 0 < d)
    (f : (Fin k → ℕ) → R) :
    (∑ v ∈ factorLabels k d, if Monotone v ∧ (∀ i, Nat.Prime (v i)) then f v else 0) =
      if d.primeFactorsList.length = k then f (orderedPrimeLabels k d) else 0 := by
  by_cases h : d.primeFactorsList.length = k
  · obtain ⟨hmem, hord, hp⟩ := orderedPrimeLabels_spec hd h
    rw [if_pos h, sum_eq_single_of_mem (orderedPrimeLabels k d) hmem]
    · rw [if_pos ⟨hord, hp⟩]
    · intro v hv hne
      exact if_neg fun hv' ↦ hne (eq_orderedPrimeLabels_of_mem hv hv'.1 hv'.2).2
  · rw [if_neg h]
    refine sum_eq_zero fun v hv ↦ if_neg fun hv' ↦ ?_
    exact h (eq_orderedPrimeLabels_of_mem hv hv'.1 hv'.2).1

theorem orderedPrimeLabels_ge_iff {k d : ℕ} (h : d.primeFactorsList.length = k) (Z : ℕ) :
    (∀ i, Z ≤ orderedPrimeLabels k d i) ↔ ∀ p ∈ d.primeFactors, Z ≤ p := by
  have he := @List.forall_mem_ofFn_iff ℕ k (orderedPrimeLabels k d) (fun p ↦ Z ≤ p)
  rw [ofFn_orderedPrimeLabels h] at he
  simpa only [Nat.mem_primeFactors_iff_mem_primeFactorsList] using he.symm

#print axioms sum_sorted_prime_factorLabels
#print axioms orderedPrimeLabels_ge_iff

end GoldbachT12.B1
