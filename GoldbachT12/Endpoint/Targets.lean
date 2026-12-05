import GoldbachT12.Endpoint.EnergyClosure
import GoldbachT12.Endpoint.GrowthParameters

/-! Target sets and the elementary facts about energy used in the endpoint counts. -/

open scoped BigOperators

namespace GoldbachT12.Endpoint

noncomputable section

def goldbachRepresentations (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p ↦ p.Prime ∧ (n-p).Prime)).card

def boundedPrimeDifferences (X n : ℕ) : ℕ :=
  ((Finset.Ioc X (2*X)).filter (fun p ↦ p.Prime ∧ (p+n).Prime ∧ 2*X < p+n ∧ p+n ≤ 4*X)).card

def natEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩

def fewSums (X : ℕ) (b : ℝ) : Finset ℤ :=
  ((Finset.Icc X (2*X)).filter (fun n ↦ Even n ∧ (goldbachRepresentations n:ℝ) ≤ b*(n:ℝ)/(Real.log n)^2)).map natEmbedding

def fewDifferences (X : ℕ) (b : ℝ) : Finset ℤ :=
  ((Finset.Icc X (2*X)).filter (fun n ↦ Even n ∧ (boundedPrimeDifferences X n:ℝ) ≤ b*(X:ℝ)/(Real.log X)^2)).map natEmbedding

def classicalExceptions (X : ℕ) : Finset ℤ :=
  ((Finset.Icc 4 X).filter (fun n ↦ Even n ∧ goldbachRepresentations n = 0)).map natEmbedding

def sumQuarter (X : ℕ) (b : ℝ) (j : Fin 4) : Finset ℤ :=
  (fewSums X b).filter (fun n ↦ (j.val:ℤ)*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ ((j.val:ℤ)+1)*X)

theorem fewSums_bounds {X : ℕ} {b : ℝ} {n : ℤ} (hn : n ∈ fewSums X b) : (X:ℤ) ≤ n ∧ n ≤ 2*X := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
  change (X:ℤ) ≤ (u:ℤ) ∧ (u:ℤ) ≤ 2*X
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem fewDifferences_bounds {X : ℕ} {b : ℝ} {n : ℤ} (hn : n ∈ fewDifferences X b) : (X:ℤ) ≤ n ∧ n ≤ 2*X := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
  change (X:ℤ) ≤ (u:ℤ) ∧ (u:ℤ) ≤ 2*X
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem sumQuarters_cover {X : ℕ} {b : ℝ} {n : ℤ} (hn : n ∈ fewSums X b) : ∃ j : Fin 4, n ∈ sumQuarter X b j := by
  obtain ⟨h₁,h₂⟩ := fewSums_bounds hn
  have hX : (0:ℤ) ≤ X := by positivity
  by_cases h0 : 4*(n-X) ≤ X
  · exact ⟨0,Finset.mem_filter.mpr ⟨hn,by change 0*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ (0+1)*X; omega⟩⟩
  by_cases h1 : 4*(n-X) ≤ 2*(X:ℤ)
  · exact ⟨1,Finset.mem_filter.mpr ⟨hn,by change 1*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ (1+1)*X; omega⟩⟩
  by_cases h2 : 4*(n-X) ≤ 3*(X:ℤ)
  · exact ⟨2,Finset.mem_filter.mpr ⟨hn,by change 2*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ (2+1)*X; omega⟩⟩
  · exact ⟨3,Finset.mem_filter.mpr ⟨hn,by change 3*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ (3+1)*X; omega⟩⟩

theorem additiveEnergy_mono {A B : Finset ℤ} (hAB : A ⊆ B) (k : ℕ) : additiveEnergy k A ≤ additiveEnergy k B := by
  let e (x : A) : B := ⟨x,hAB x.2⟩
  let mapTuple (v : Tuple A k) : Tuple B k := fun i ↦ e (v i)
  have inj : Function.Injective mapTuple := by
    intro u v h
    funext i
    apply Subtype.ext
    exact congrArg (fun f : Tuple B k ↦ (f i : ℤ)) h
  unfold additiveEnergy
  refine Finset.card_le_card_of_injOn (fun p : Tuple A k × Tuple A k ↦ (mapTuple p.1,mapTuple p.2)) ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro a _ b _ hab
    exact Prod.ext (inj (congrArg Prod.fst hab)) (inj (congrArg Prod.snd hab))

theorem additiveEnergy_one (A : Finset ℤ) : additiveEnergy 1 A = A.card := by
  classical
  unfold additiveEnergy
  rw [← Fintype.card_coe A, ← Finset.card_univ]
  refine Finset.card_nbij' (fun p : Tuple A 1 × Tuple A 1 ↦ p.1 0)
    (fun a : A ↦ ((fun _ : Fin 1 ↦ a),(fun _ : Fin 1 ↦ a))) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · intro a _
    simp
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    simp only [Fin.sum_univ_one] at hh
    apply Prod.ext
    · funext i
      rw [Fin.eq_zero i]
    · funext i
      rw [Fin.eq_zero i]
      exact Subtype.ext hh
  · exact fun _ _ ↦ rfl

theorem energy_count_bound (A : Finset ℤ) {M : ℝ} (hM : 0 < M)
    (h : A.Nonempty → (A.card:ℝ)^2 * M ≤ (additiveEnergy 1 A:ℝ)) : (A.card:ℝ) ≤ M⁻¹ := by
  by_cases hA : A.Nonempty
  · have hcard : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
    specialize h hA
    rw [additiveEnergy_one, pow_two, mul_assoc] at h
    have hh : (A.card:ℝ)*M ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using h) hcard
    rw [← one_div]
    exact (le_div_iff₀ hM).2 hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero]
    exact inv_nonneg.mpr hM.le

#print axioms sumQuarters_cover
#print axioms additiveEnergy_mono
#print axioms additiveEnergy_one
#print axioms energy_count_bound

end
end GoldbachT12.Endpoint
