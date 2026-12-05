import GoldbachT12.L15.Fourier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic

/-! The normalized tuple-sum law and its exact spectrum and collision energy. -/

open scoped BigOperators

namespace GoldbachT12.Endpoint

noncomputable section

abbrev Tuple (A : Finset ℤ) (k : ℕ) := Fin k → A

def tupleSum {A : Finset ℤ} {k : ℕ} (v : Tuple A k) : ℤ := ∑ i, (v i : ℤ)

def tupleSums (A : Finset ℤ) (k : ℕ) : Finset ℤ := (Finset.univ : Finset (Tuple A k)).image tupleSum

def tupleFiber (A : Finset ℤ) (k : ℕ) (n : ℤ) : Finset (Tuple A k) :=
  Finset.univ.filter (fun v ↦ tupleSum v = n)

theorem fiber_card_pos_iff {A : Finset ℤ} {k : ℕ} {n : ℤ} :
    0 < (tupleFiber A k n).card ↔ n ∈ tupleSums A k := by
  simp only [tupleFiber, tupleSums, Finset.card_pos, Finset.nonempty_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem sum_tuple_fibers {R : Type*} [Semiring R] (A : Finset ℤ) (k : ℕ) (f : ℤ → R) :
    ∑ v : Tuple A k, f (tupleSum v) = ∑ n ∈ tupleSums A k, ((tupleFiber A k n).card:R) * f n := by
  classical
  calc
    _ = ∑ n ∈ tupleSums A k, ∑ v ∈ tupleFiber A k n, f (tupleSum v) :=
      (Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem _ hv) _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc
        _ = ∑ _v ∈ tupleFiber A k n, f n := Finset.sum_congr rfl fun v hv ↦ by
          rw [(Finset.mem_filter.mp hv).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cardinal_tuple (A : Finset ℤ) (k : ℕ) : Fintype.card (Tuple A k) = A.card^k := by
  simp [Tuple]

def tupleCoefficients (A : Finset ℤ) (k : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (tupleSums A k) (fun n ↦ ((tupleFiber A k n).card:ℝ) / (A.card:ℝ)^k) (by
    intro n hn
    refine fiber_card_pos_iff.mp (Nat.pos_of_ne_zero fun hz ↦ hn ?_)
    simp [hz])

theorem tupleCoefficients_apply (A : Finset ℤ) (k : ℕ) (n : ℤ) :
    tupleCoefficients A k n = ((tupleFiber A k n).card:ℝ) / (A.card:ℝ)^k := Finsupp.onFinset_apply

theorem tupleCoefficients_support {A : Finset ℤ} (hA : A.Nonempty) (k : ℕ) :
    (tupleCoefficients A k).support = tupleSums A k := by
  have hpos : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  ext n
  rw [Finsupp.mem_support_iff, tupleCoefficients_apply, div_ne_zero_iff, and_iff_left (pow_ne_zero _ hpos.ne'),
    Nat.cast_ne_zero, ← fiber_card_pos_iff]
  exact Nat.pos_iff_ne_zero.symm

def tupleProbability {A : Finset ℤ} (hA : A.Nonempty) (k : ℕ) : ProbabilityWeight where
  coeff := tupleCoefficients A k
  nonneg := fun n ↦ by rw [tupleCoefficients_apply]; positivity
  mass_one := by
    have hpos : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    rw [tupleCoefficients_support hA]
    simp only [tupleCoefficients_apply, ← Finset.sum_div]
    have hs := sum_tuple_fibers A k (fun _ ↦ (1:ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, cardinal_tuple, Nat.cast_pow] at hs
    rw [← hs, div_self (pow_ne_zero _ hpos.ne')]

theorem additiveEnergy_fiber_sq (A : Finset ℤ) (k : ℕ) :
    additiveEnergy k A = ∑ n ∈ tupleSums A k, (tupleFiber A k n).card^2 := by
  classical
  calc
    _ = ∑ (h : Tuple A k × Tuple A k), if tupleSum h.1 = tupleSum h.2 then (1:ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp only [additiveEnergy, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, tupleSum]
      congr 1
    _ = ∑ v : Tuple A k, (tupleFiber A k (tupleSum v)).card := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      simp only [tupleFiber, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, eq_comm]
    _ = _ := by simpa only [Nat.cast_id, pow_two] using sum_tuple_fibers A k (fun n ↦ (tupleFiber A k n).card)

theorem tupleProbability_squareMass {A : Finset ℤ} (hA : A.Nonempty) (k : ℕ) :
    (tupleProbability hA k).squareMass = (additiveEnergy k A : ℝ) / (A.card:ℝ)^(2*k) := by
  simp only [ProbabilityWeight.squareMass, tupleProbability, tupleCoefficients_support hA,
    tupleCoefficients_apply, additiveEnergy_fiber_sq, Nat.cast_sum, Nat.cast_pow,
    div_pow, ← Finset.sum_div, ← pow_mul, Nat.mul_comm k 2]

private theorem phase_tupleSum {A : Finset ℤ} {k : ℕ} (v : Tuple A k) (α : Torus) :
    phase (tupleSum v) α = ∏ i, phase (v i : ℤ) α := by
  unfold tupleSum
  let e : ℤ →+ Additive ℂ :=
    { toFun := fun m ↦ Additive.ofMul (phase m α)
      map_zero' := L15.phase_zero α
      map_add' := fun a b ↦ phase_add a b α }
  exact congrArg Additive.toMul (map_sum e (fun i ↦ (v i : ℤ)) Finset.univ)

private theorem sum_tuple_phase (A : Finset ℤ) (k : ℕ) (α : Torus) :
    (∑ v : Tuple A k, phase (tupleSum v) α) = (setFourier A α)^k := by
  simp only [phase_tupleSum]
  have hattach : (Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset A))) = Finset.univ := by
    ext v
    simp [Fintype.mem_piFinset]
  rw [← hattach, Finset.sum_prod_piFinset (ι := Fin k) (Finset.univ : Finset A)
    (fun _ n ↦ phase (n:ℤ) α)]
  have h : (∑ n : A, phase (n:ℤ) α) = setFourier A α :=
    Finset.sum_coe_sort A (fun n ↦ phase n α)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tupleProbability_fourier {A : Finset ℤ} (hA : A.Nonempty) (k : ℕ) (α : Torus) :
    (tupleProbability hA k).fourier α = (setFourier A α / (A.card:ℂ))^k := by
  unfold ProbabilityWeight.fourier fourierSum
  simp only [tupleProbability, tupleCoefficients_support hA, tupleCoefficients_apply, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow, div_pow, div_mul_eq_mul_div, ← Finset.sum_div, ← sum_tuple_fibers,
    sum_tuple_phase]

theorem tupleProbability_spectrum {A : Finset ℤ} (hA : A.Nonempty) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 ≤ η) : S (tupleProbability hA k) (η^k) = setSpectrum A η := by
  ext α
  have hpos : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  simp only [S, setSpectrum, Set.mem_ofPred_eq, tupleProbability_fourier hA, norm_pow, norm_div, Complex.norm_natCast]
  constructor
  · intro h
    exact (le_div_iff₀ hpos).mp (le_of_pow_le_pow_left₀ hk.ne' (by positivity) h)
  · intro h
    exact pow_le_pow_left₀ hη ((le_div_iff₀ hpos).mpr h) _

theorem tupleProbability_span {A : Finset ℤ} (hA : A.Nonempty) (k : ℕ) {a : ℤ} {D : ℝ}
    (hD : ∀ v ∈ A, a ≤ v ∧ (v-a : ℤ) ≤ D) :
    (tupleProbability hA k).HasSpanAtMost ((k:ℝ)*D) := by
  refine ⟨(k:ℤ)*a, ?_⟩
  intro n hn
  change n ∈ (tupleCoefficients A k).support at hn
  rw [tupleCoefficients_support hA] at hn
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hn
  have h₁ : ((k:ℤ)*a) ≤ tupleSum v := by
    simpa only [tupleSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun j _ ↦ (hD (v j) (v j).2).1)
  have h₂ : (((tupleSum v - (k:ℤ)*a : ℤ):ℝ)) ≤ (k:ℝ)*D := by
    have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun j _ ↦ (hD (v j) (v j).2).2)
    simpa only [tupleSum, Int.cast_sub, Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hp
  exact ⟨h₁,h₂⟩

#print axioms additiveEnergy_fiber_sq
#print axioms tupleProbability_squareMass
#print axioms tupleProbability_fourier
#print axioms tupleProbability_spectrum
#print axioms tupleProbability_span

end
end GoldbachT12.Endpoint
