import GoldbachT12.L15.HighRows
import GoldbachT12.L15.LowRows
import GoldbachT12.L15.FareyEnvelope
import GoldbachT12.L15.L2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Combining high rows, low rows and the thin error for a finite family of rectangles. -/

open scoped BigOperators
open MeasureTheory

namespace GoldbachT12
namespace L15

structure PrimeRectangle where
  M : ℕ
  N : ℕ
  M_pos : 0 < M
  N_pos : 0 < N
  short : Finset ℕ
  short_box : short ⊆ Finset.Ico N (2 * N)
  short_prime : ∀ n ∈ short, Nat.Prime n
  modes : Finset ℕ
  coefficient : ℕ → ℂ
  longWeight : ℕ → ℕ → ℂ
  shortWeight : ℕ → ℕ → ℂ

noncomputable section

def PrimeRectangle.mode (r : PrimeRectangle) (m : ℕ) :=
  rectangleMode r.M r.short (r.longWeight m) (r.shortWeight m)

def PrimeRectangle.value (r : PrimeRectangle) (α : Torus) : ℂ :=
  ∑ m ∈ r.modes, r.coefficient m * r.mode m α

theorem continuous_rectangle_mode (r : PrimeRectangle) (m : ℕ) : Continuous (r.mode m) :=
  continuous_finsetSum (Finset.range r.M) (fun u _ ↦ continuous_const.mul
    (continuous_shortMode r.short (r.shortWeight m) (r.M + u : ℕ)))

/-- The finite form of the final high/low splitting in L15. -/
theorem integrate_rectangle_mixture {ι : Type*} (I : Finset ι) (r : ι → PrimeRectangle)
    {U : Set Torus} (hU : MeasurableSet U) (p : ProbabilityWeight) {σ v : ℝ}
    (hσ : 0 < σ) (hspec : U ⊆ S p σ) (hv : 0 ≤ v)
    (F W E : Torus → ℂ) (hF : MemLp F 2 haar) (hW : MemLp W 2 haar) (hE : MemLp E 2 haar)
    (hdecomp : ∀ α ∈ U, W α = E α + ∑ i ∈ I, (r i).value α)
    (hbudget : ι → ℝ) (bmax : ℝ) (hbmax : 0 ≤ bmax)
    (hhigh : ∀ i ∈ I, squareIntegral (highRows p (r i).M (r i).N (r i).short v U) F ≤ hbudget i)
    (hb : ∀ i ∈ I, ∀ m ∈ (r i).modes, ∀ n ∈ (r i).short, ‖(r i).shortWeight m n‖ ≤ bmax)
    {Bhigh Berr Bmode : ℝ} (hBhigh : 0 ≤ Bhigh) (hBerr : 0 ≤ Berr) (hBmode : 0 ≤ Bmode)
    (hHp : (∑ i ∈ I, hbudget i) * squareIntegral U W ≤ Bhigh^2)
    (hEp : squareIntegral U F * squareIntegral U E ≤ Berr^2)
    (hLp : ∀ i ∈ I, ∀ m ∈ (r i).modes, squareIntegral U F *
      (2 * (σ^2)⁻¹ * (∑ u ∈ Finset.range (r i).M, ‖(r i).longWeight m ((r i).M + u)‖^2) *
        bmax^2 * (v * (r i).N)) ≤ Bmode^2) :
    mixedIntegral U F W ≤ Bhigh + Berr + ∑ i ∈ I,
      (∑ m ∈ (r i).modes, ‖(r i).coefficient m‖) * Bmode := by
  classical
  let G₀ (i : ι) := highRows p (r i).M (r i).N (r i).short v U
  let G := ⋃ i ∈ I, G₀ i
  let V := U \ G
  have hG₀ (i : ι) : MeasurableSet (G₀ i) := measurableSet_highRows p _ _ _ v hU
  have hG : MeasurableSet G := I.measurableSet_biUnion (fun i _ ↦ hG₀ i)
  have hV : MeasurableSet V := hU.diff hG
  have hVU : V ⊆ U := Set.sdiff_subset
  have hGU : G ⊆ U := by
    intro α hα
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hα
    exact (Set.mem_iUnion.mp hi).2.1
  have hGsq : squareIntegral G F ≤ ∑ i ∈ I, hbudget i := by
    unfold squareIntegral
    refine (integral_finset_cover_le hG (hF.integrable_norm_pow (by decide)) (fun _ ↦ sq_nonneg _)
      I G₀ (fun i _ ↦ hG₀ i) (fun α hα ↦ ?_)).trans (Finset.sum_le_sum hhigh)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hα
    obtain ⟨hi, hmem⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, hi, hmem⟩
  have hGmix : mixedIntegral G F W ≤ Bhigh := by
    refine mixed_cauchy_le hF hW hBhigh ?_
    exact (mul_le_mul hGsq (squareIntegral_mono hW hGU) (squareIntegral_nonneg G W)
      ((squareIntegral_nonneg G F).trans hGsq)).trans hHp
  have hEmix : mixedIntegral V F E ≤ Berr :=
    mixed_cauchy_le hF hE hBerr ((mul_le_mul (squareIntegral_mono hF hVU) (squareIntegral_mono hE hVU)
      (squareIntegral_nonneg V E) (squareIntegral_nonneg U F)).trans hEp)
  have hmode (i : ι) (m : ℕ) : MemLp ((r i).mode m) 2 haar :=
    (continuous_rectangle_mode (r i) m).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLmix (i : ι) (hi : i ∈ I) (m : ℕ) (hm : m ∈ (r i).modes) :
      mixedIntegral V F ((r i).mode m) ≤ Bmode := by
    have hrow : ∀ α ∈ V, primeRow p (r i).M (r i).N (r i).short α ≤ v * (r i).N := by
      intro α hα
      exact le_of_lt (lt_of_not_ge (fun hh ↦ hα.2 (Set.mem_iUnion.mpr ⟨i,
        Set.mem_iUnion.mpr ⟨hi, hα.1, hh⟩⟩)))
    have hL := integrate_lowRows_mode hV p hσ (hVU.trans hspec) (r i).M_pos (r i).N
      (r i).short (r i).short_box ((r i).longWeight m) ((r i).shortWeight m) hbmax (hb i hi m hm)
      (mul_nonneg hv (Nat.cast_nonneg _)) hrow
    refine mixed_cauchy_le hF (hmode i m) hBmode ?_
    exact (mul_le_mul (squareIntegral_mono hF hVU) hL
      (squareIntegral_nonneg V ((r i).mode m)) (squareIntegral_nonneg U F)).trans (hLp i hi m hm)
  have hpoint (α : Torus) (hα : α ∈ V) : ‖F α‖ * ‖W α‖ ≤ ‖F α‖ * ‖E α‖ +
      ∑ i ∈ I, ∑ m ∈ (r i).modes, ‖(r i).coefficient m‖ * (‖F α‖ * ‖(r i).mode m α‖) := by
    rw [hdecomp α (hVU hα)]
    have hsum : ‖∑ i ∈ I, (r i).value α‖ ≤
        ∑ i ∈ I, ∑ m ∈ (r i).modes, ‖(r i).coefficient m‖ * ‖(r i).mode m α‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        simpa only [PrimeRectangle.value, norm_mul] using
          norm_sum_le (r i).modes (fun m ↦ (r i).coefficient m * (r i).mode m α))
    have h := mul_le_mul_of_nonneg_left ((norm_add_le (E α) _).trans (add_le_add_right hsum ‖E α‖))
      (norm_nonneg (F α))
    simpa only [mul_add, Finset.mul_sum, mul_left_comm ‖F α‖] using h
  have hint (i : ι) (m : ℕ) : Integrable (fun α ↦ ‖(r i).coefficient m‖ * (‖F α‖ * ‖(r i).mode m α‖)) haar :=
    (mixed_integrable hF (hmode i m)).const_mul _
  have hVmix : mixedIntegral V F W ≤ Berr + ∑ i ∈ I,
        (∑ m ∈ (r i).modes, ‖(r i).coefficient m‖) * Bmode := by
    unfold mixedIntegral at hEmix hLmix ⊢
    calc
      _ ≤ ∫ α in V, (‖F α‖ * ‖E α‖ + ∑ i ∈ I, ∑ m ∈ (r i).modes,
          ‖(r i).coefficient m‖ * (‖F α‖ * ‖(r i).mode m α‖)) ∂haar :=
        setIntegral_mono_on (mixed_integrable hF hW).integrableOn
          ((mixed_integrable hF hE).integrableOn.add (integrable_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun m _ ↦ (hint i m).integrableOn)) hV hpoint
      _ = (∫ α in V, ‖F α‖ * ‖E α‖ ∂haar) + ∑ i ∈ I, ∑ m ∈ (r i).modes,
          ‖(r i).coefficient m‖ * (∫ α in V, ‖F α‖ * ‖(r i).mode m α‖ ∂haar) := by
        rw [integral_add (mixed_integrable hF hE).integrableOn
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦ (hint i m).integrableOn),
          integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun m _ ↦ (hint i m).integrableOn)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ (fun m _ ↦ (hint i m).integrableOn)]
        simp only [integral_const_mul]
      _ ≤ _ := add_le_add hEmix (Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hLmix i hi m hm) (norm_nonneg _))
  have hsplit : U = G ∪ V := (Set.union_sdiff_cancel hGU).symm
  rw [hsplit, mixedIntegral, setIntegral_union (Set.disjoint_sdiff_right) hV
    (mixed_integrable hF hW).integrableOn (mixed_integrable hF hW).integrableOn]
  exact (add_le_add hGmix hVmix).trans_eq (by ring)

#print axioms integrate_rectangle_mixture

end
end L15
end GoldbachT12
