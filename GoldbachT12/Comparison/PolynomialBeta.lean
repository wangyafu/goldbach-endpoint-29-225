import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-! The polynomial beta integral used in each coordinate slice of a simplex. -/

open MeasureTheory
open scoped Interval

namespace GoldbachT12.T12

private theorem polynomialBeta_succ (a b : ℕ) (R : ℝ) :
    ((a:ℝ)+1)*(∫ x in (0:ℝ)..R, x^a*(R-x)^(b+1)) =
      ((b:ℝ)+1)*(∫ x in (0:ℝ)..R, x^(a+1)*(R-x)^b) := by
  let u (x : ℝ) := x^(a+1)
  let v (x : ℝ) := (R-x)^(b+1)
  let du (x : ℝ) := ((a:ℝ)+1)*x^a
  let dv (x : ℝ) := -((b:ℝ)+1)*(R-x)^b
  have hcu : Continuous u := continuous_id.pow _
  have hcv : Continuous v := (continuous_const.sub continuous_id).pow _
  have hcdu : Continuous du := continuous_const.mul (continuous_id.pow _)
  have hcdv : Continuous dv := continuous_const.mul ((continuous_const.sub continuous_id).pow _)
  have hdu (x : ℝ) : HasDerivAt u (du x) x := by
    simpa [u, du] using (hasDerivAt_pow (a+1) x)
  have hdv (x : ℝ) : HasDerivAt v (dv x) x := by
    have h := ((hasDerivAt_const x R).sub (hasDerivAt_id x)).pow (b+1)
    have he : dv x = ((↑(b+1):ℝ)*(R-(id x))^(b+1-1))*(0-1) := by
      simp only [dv,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_sub,id_eq]
      ring
    rw [he]
    exact h
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hcu.continuousOn hcv.continuousOn (fun x _ ↦ hdu x) (fun x _ ↦ hdv x)
    (hcdu.intervalIntegrable 0 R) (hcdv.intervalIntegrable 0 R)
  have hL (x : ℝ) : u x*dv x = (-((b:ℝ)+1))*(x^(a+1)*(R-x)^b) := by dsimp [u,dv]; ring
  have hR (x : ℝ) : du x*v x = ((a:ℝ)+1)*(x^a*(R-x)^(b+1)) := by dsimp [du,v]; ring
  have hu0 : u 0 = 0 := zero_pow (by omega)
  have hvR : v R = 0 := by dsimp only [v]; rw [sub_self,zero_pow (by omega)]
  simp_rw [hL,hR,intervalIntegral.integral_const_mul] at h
  simp only [hu0,hvR,mul_zero,zero_mul,sub_zero] at h
  nlinarith only [h]

theorem integral_polynomialBeta (a b : ℕ) (R : ℝ) :
    (∫ x in (0:ℝ)..R, x^a*(R-x)^b) =
      R^(a+b+1) * ((a.factorial:ℝ)*b.factorial) / ((a+b+1).factorial:ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,add_zero,Nat.factorial_zero,Nat.cast_one]
    rw [integral_pow, zero_pow (by omega : a+1 ≠ 0),sub_zero,Nat.factorial_succ,Nat.cast_mul]
    have hA : (a.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    field_simp
    norm_cast
  | succ b ih =>
    have h := polynomialBeta_succ a b R
    rw [ih (a+1)] at h
    have hn : (a:ℝ)+1 ≠ 0 := by positivity
    have hsolve : (∫ x in (0:ℝ)..R, x^a*(R-x)^(b+1)) =
        (((b:ℝ)+1)*(R^(a+1+b+1)*(((a+1).factorial:ℝ)*b.factorial)/((a+1+b+1).factorial:ℝ)))/((a:ℝ)+1) :=
      (eq_div_iff hn).mpr (by simpa only [mul_comm] using h)
    rw [hsolve]
    have harg : a+1+b+1 = a+(b+1)+1 := by omega
    rw [harg, Nat.factorial_succ a, Nat.factorial_succ b, Nat.cast_mul,Nat.cast_mul]
    push_cast
    field_simp

#print axioms integral_polynomialBeta

end GoldbachT12.T12
