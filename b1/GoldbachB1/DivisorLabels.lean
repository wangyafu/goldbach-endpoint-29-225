import GoldbachT12.L16.Branch

/-! The DS6 divisor columns use the same ordered factorizations as the L16 branches. -/

open Finset

namespace GoldbachT12.B1

open L16

theorem sum_factorLabels_cons {R : Type*} [AddCommMonoid R] {d n : ℕ} (hn : 0 < n)
    (f : (Fin (d + 1) → ℕ) → R) :
    (∑ v ∈ factorLabels (d + 1) n, f v) =
      ∑ u ∈ n.divisors, ∑ v ∈ factorLabels d (n / u), f (Fin.cons u v) := by
  rw [sum_sigma' n.divisors (fun u ↦ factorLabels d (n / u)) (fun u v ↦ f (Fin.cons u v))]
  refine sum_bij' (fun v _ ↦ ⟨v 0, Fin.tail v⟩) (fun w _ ↦ Fin.cons w.1 w.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have hd := factorLabels_dvd hv (0 : Fin (d + 1))
    have h₀ := Nat.pos_of_dvd_of_pos hd hn
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩,
      mem_factorLabels.mpr ⟨?_, Or.inl (Nat.div_pos (Nat.le_of_dvd hn hd) h₀).ne'⟩⟩
    have he := (mem_factorLabels.mp hv).1
    rw [Fin.prod_univ_succ] at he
    exact Nat.eq_of_mul_eq_mul_left h₀ (he.trans (Nat.mul_div_cancel' hd).symm)
  · intro w hw
    have ⟨hu, hv⟩ := mem_sigma.mp hw
    apply mem_factorLabels.mpr
    refine ⟨?_, Or.inl hn.ne'⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, (mem_factorLabels.mp hv).1]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)
  · intro v _
    exact Fin.cons_self_tail v
  · intro ⟨u, v⟩ _
    simp only [Fin.cons_zero, Fin.tail_cons]
  · intro v _
    rw [Fin.cons_self_tail]

theorem sum_factorLabels_one {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (f : (Fin 1 → ℕ) → R) : (∑ v ∈ factorLabels 1 n, f v) = f (fun _ ↦ n) := by
  have he : factorLabels 1 n = {fun _ ↦ n} := by
    ext v
    rw [mem_factorLabels, Fintype.prod_unique, mem_singleton]
    exact ⟨fun h ↦ funext (fun i ↦ (congrArg v (Subsingleton.elim i default)).trans h.1),
      fun h ↦ ⟨congrFun h default, Or.inl hn.ne'⟩⟩
  simp only [he, sum_singleton]

theorem sum_factorLabels_two {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (f : (Fin 2 → ℕ) → R) :
    (∑ v ∈ factorLabels 2 n, f v) = ∑ u ∈ n.divisors, f (Fin.cons u (fun _ ↦ n / u)) := by
  rw [sum_factorLabels_cons hn]
  refine sum_congr rfl fun u hu ↦ ?_
  have hd := Nat.dvd_of_mem_divisors hu
  exact sum_factorLabels_one (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)) _

theorem sum_factorLabels_three {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 0 < n)
    (f : (Fin 3 → ℕ) → R) :
    (∑ v ∈ factorLabels 3 n, f v) =
      ∑ p ∈ n.divisors, ∑ u ∈ (n / p).divisors,
        f (Fin.cons p (Fin.cons u (fun _ ↦ (n / p) / u))) := by
  rw [sum_factorLabels_cons hn]
  refine sum_congr rfl fun p hp ↦ ?_
  have hd := Nat.dvd_of_mem_divisors hp
  exact sum_factorLabels_two (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)) _

#print axioms sum_factorLabels_cons
#print axioms sum_factorLabels_two
#print axioms sum_factorLabels_three

end GoldbachT12.B1
