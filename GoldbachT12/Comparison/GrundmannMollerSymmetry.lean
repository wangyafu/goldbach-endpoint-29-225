import GoldbachT12.Comparison.GrundmannMoller
import GoldbachT12.Comparison.OrderedCompositions
import GoldbachT12.Comparison.CubatureConvolution
import Mathlib.Data.Fin.Tuple.Sort

/-! Grundmann–Möller symmetric moment checks only need sorted exponent tuples. -/

open scoped BigOperators
open Finset.Nat

namespace GoldbachT12.T12

private def oddCoordinate {n : ℕ} (r : ℕ) (a : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℚ :=
  (2*(a i:ℚ)+1)/((n+1+2*r:ℕ):ℚ)

private def layerWeight (n s j : ℕ) : ℚ :=
  (-1:ℚ)^j*n.factorial*((n+1+2*(s-j):ℕ):ℚ)^(2*s+1) /
    ((4:ℚ)^s*j.factorial*(n+1+2*s-j).factorial)

private theorem barycentric_oddCoordinate {n r : ℕ} {a : Fin (n+1) → ℕ} (ha : ∑ i, a i = r) :
    barycentric (fun i : Fin n ↦ oddCoordinate r a i.succ) = oddCoordinate r a := by
  have hd : (((n+1+2*r:ℕ):ℚ)) ≠ 0 := by positivity
  have hsum : ∑ i, oddCoordinate r a i = 1 := by
    unfold oddCoordinate
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ha]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  change 1 - (∑ j : Fin n, oddCoordinate r a j.succ) = oddCoordinate r a 0
  rw [Fin.sum_univ_succ] at hsum
  linarith only [hsum]

private theorem grundmannMollerLayer_moment (n s j : ℕ) (a : Fin (n+1) → ℕ) :
    cubatureMoment (grundmannMollerLayer n s j) a =
      ∑ b ∈ antidiagonalTuple (n+1) (s-j), layerWeight n s j * ∏ i, (oddCoordinate (s-j) b i)^a i := by
  unfold cubatureMoment grundmannMollerLayer
  rw [List.map_map]
  change ((List.Nat.antidiagonalTuple (n+1) (s-j)).map (fun b ↦ layerWeight n s j *
    ∏ i, (barycentric (fun l : Fin n ↦ oddCoordinate (s-j) b l.succ) i)^a i)).sum = _
  have he : ((List.Nat.antidiagonalTuple (n+1) (s-j)).map (fun b ↦ layerWeight n s j *
      ∏ i, (barycentric (fun l : Fin n ↦ oddCoordinate (s-j) b l.succ) i)^a i)) =
      (List.Nat.antidiagonalTuple (n+1) (s-j)).map (fun b ↦ layerWeight n s j * ∏ i, (oddCoordinate (s-j) b i)^a i) := by
    apply List.map_congr_left
    intro b hb
    rw [barycentric_oddCoordinate (List.Nat.mem_antidiagonalTuple.mp hb)]
  rw [he]
  rfl

private theorem grundmannMollerLayer_moment_perm {n : ℕ} (s j : ℕ) (a : Fin (n+1) → ℕ)
    (σ : Equiv.Perm (Fin (n+1))) :
    cubatureMoment (grundmannMollerLayer n s j) (a ∘ σ) = cubatureMoment (grundmannMollerLayer n s j) a := by
  rw [grundmannMollerLayer_moment,grundmannMollerLayer_moment]
  refine Finset.sum_nbij' (fun b ↦ b ∘ σ.symm) (fun b ↦ b ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_antidiagonalTuple.mpr ((Equiv.sum_comp σ.symm b).trans (mem_antidiagonalTuple.mp hb))
  · intro b hb
    exact mem_antidiagonalTuple.mpr ((Equiv.sum_comp σ b).trans (mem_antidiagonalTuple.mp hb))
  · intro b _; funext i; simp
  · intro b _; funext i; simp
  · intro b _
    congr 1
    simpa only [Function.comp_apply,oddCoordinate,Equiv.symm_apply_apply] using
      Equiv.prod_comp σ (fun i ↦ (oddCoordinate (s-j) (b ∘ σ.symm) i)^a i)

theorem grundmannMoller_moment_perm {n : ℕ} (s : ℕ) (a : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    cubatureMoment (grundmannMollerNodes n s) (a ∘ σ) = cubatureMoment (grundmannMollerNodes n s) a := by
  unfold grundmannMollerNodes
  generalize List.range (s+1) = ls
  induction ls with
  | nil => rfl
  | cons j js ih =>
    have happend (u v : List (RationalSimplexNode n)) (b : Fin (n+1) → ℕ) :
        cubatureMoment (u++v) b = cubatureMoment u b + cubatureMoment v b := by
      simp [cubatureMoment,List.sum_append]
    rw [List.flatMap_cons, happend, happend, grundmannMollerLayer_moment_perm s j a σ, ih]

theorem rationalSimplexMoment_perm {n : ℕ} (a : Fin (n+1) → ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    rationalSimplexMoment (a ∘ σ) = rationalSimplexMoment a := by
  unfold rationalSimplexMoment
  have he := Equiv.prod_comp σ (fun i ↦ ((a i).factorial:ℚ))
  rw [show (∑ i, (a ∘ σ) i) = ∑ i, a i from Equiv.sum_comp σ a]
  rw [show (∏ i, (((a ∘ σ) i).factorial:ℚ)) = ∏ i, ((a i).factorial:ℚ) from he]

/-- The same rational moment, using one integer convolution for all layers. -/
def grundmannMollerMomentFast {n : ℕ} (s : ℕ) (a : Fin (n+1) → ℕ) : ℚ :=
  let coeff := oddPowerCoefficients (n+1) a s
  let total := ∑ i, a i
  ((List.range (s+1)).map (fun j ↦ layerWeight n s j * (coeff[s-j]?.getD 0:ℚ) /
    ((n+1+2*(s-j):ℕ):ℚ)^total)).sum

private theorem layerMoment_eq_convolution {n : ℕ} (s j : ℕ) (a : Fin (n+1) → ℕ) :
    cubatureMoment (grundmannMollerLayer n s j) a = layerWeight n s j *
      ((oddPowerCoefficients (n+1) a s)[s-j]?.getD 0:ℚ) / ((n+1+2*(s-j):ℕ):ℚ)^(∑ i, a i) := by
  rw [grundmannMollerLayer_moment,oddPowerCoefficients_eq _ _ (Nat.sub_le _ _),Nat.cast_sum]
  let denom : ℚ := ((n+1+2*(s-j):ℕ):ℚ)^(∑ i, a i)
  have he (b : Fin (n+1) → ℕ) : (∏ i, (oddCoordinate (s-j) b i)^a i) =
      ((∏ i, (2*b i+1)^a i:ℕ):ℚ)/denom := by
    simp only [oddCoordinate,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
      Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,denom]
  simp only [he,mul_div_assoc,← Finset.sum_div,← Finset.mul_sum]
  rfl

theorem grundmannMollerMomentFast_eq {n : ℕ} (s : ℕ) (a : Fin (n+1) → ℕ) :
    grundmannMollerMomentFast s a = cubatureMoment (grundmannMollerNodes n s) a := by
  unfold grundmannMollerMomentFast grundmannMollerNodes
  dsimp only
  induction (List.range (s+1)) with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,cubatureMoment,List.map_append,List.sum_append] at ih ⊢
    rw [ih]
    exact congrArg (·+ _) (layerMoment_eq_convolution s j a).symm

def checkGrundmannMollerSorted (n s : ℕ) : Bool :=
  (List.range (2*s+2)).all (fun j ↦ (orderedCompositions (n+1) j 0).all
    (fun a ↦ decide (grundmannMollerMomentFast s a = rationalSimplexMoment a)))

theorem checkGrundmannMollerSorted_sound {n s : ℕ} (h : checkGrundmannMollerSorted n s = true) :
    checkSimplexMoments (grundmannMollerNodes n s) (2*s+1) = true := by
  unfold checkSimplexMoments
  refine List.all_eq_true.mpr fun j hj ↦ List.all_eq_true.mpr fun a ha ↦ decide_eq_true ?_
  let σ := Tuple.sort a
  have ha' : a ∘ σ ∈ orderedCompositions (n+1) j 0 :=
    mem_orderedCompositions.mpr ⟨(Equiv.sum_comp σ a).trans (List.Nat.mem_antidiagonalTuple.mp ha),
      Tuple.monotone_sort a,fun _ ↦ Nat.zero_le _⟩
  have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h j hj) (a ∘ σ) ha')
  rwa [grundmannMollerMomentFast_eq,grundmannMoller_moment_perm s a σ,rationalSimplexMoment_perm a σ] at hm

#print axioms grundmannMoller_moment_perm
#print axioms rationalSimplexMoment_perm
#print axioms grundmannMollerMomentFast_eq
#print axioms checkGrundmannMollerSorted_sound

end GoldbachT12.T12
