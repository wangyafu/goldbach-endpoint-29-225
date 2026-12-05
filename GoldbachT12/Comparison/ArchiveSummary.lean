import GoldbachT12.Comparison.OutwardPricing
import GoldbachT12.Comparison.CoupledPricing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log

/-! The separately rounded stage moments and the dyadically rounded terminal coupling
extracted from the locked T12 signature intervals. -/

open scoped BigOperators

namespace GoldbachT12.T12

def archiveMassUnit : ℕ := 10^26

def archiveScoreUnit : ℕ := 10000000

def archiveScoreLo : List ℤ :=
  [
    1725598757060343699040915396396104,
    1739559688825368565056608745165197,
    1750597276420926114177317736094397,
    430919482011835147568292827314340,
    57489971122761778443403267701175,
    2215791439731986658982544307,
    8729040585631352941420444167572
  ]

def archiveScoreHi : List ℤ :=
  [
    1725599823318801285446447134385334,
    1739560721972604535080905728127764,
    1750598468726685285680959955843499,
    430920182230023052253192031026698,
    57490047459845709004729431402305,
    2215855393571346070271049693,
    8729049797968794494164315290870
  ]

def archiveResidualLo : List ℤ :=
  [
    862017764086535747239437361200072,
    127619522678569483817698941240908,
    5081596972363111240028254324878,
    5491206729594947337755723244803,
    5191651509168007144422540577106,
    5514237623589732477258390533176,
    1179465444397896583147216287965
  ]

def archiveResidualHi : List ℤ :=
  [
    862018614538452020552964528148331,
    127619738734139690600716107421307,
    5081605528339320065916632969014,
    5491219484277767645698774782812,
    5191657206738730993771645485422,
    5514250401161306412679812217817,
    1179466943823474805020814067197
  ]

noncomputable def archivedStageIntervals : StageMomentIntervals where
  scoreLo j := (((archiveScoreLo[j-1]?.getD 0 : ℤ):ℝ))/(archiveMassUnit*archiveScoreUnit)
  scoreHi j := (((archiveScoreHi[j-1]?.getD 0 : ℤ):ℝ))/(archiveMassUnit*archiveScoreUnit)
  residualLo j := (((archiveResidualLo[j-1]?.getD 0 : ℤ):ℝ))/(archiveMassUnit*archiveScoreUnit)
  residualHi j := (((archiveResidualHi[j-1]?.getD 0 : ℤ):ℝ))/(archiveMassUnit*archiveScoreUnit)

theorem archivedStageIntervals_outward : archivedStageIntervals.outward = (archivedOutwardMean:ℝ) := by
  norm_num [StageMomentIntervals.outward, archivedStageIntervals, archivedOutwardMean, archiveScoreLo,
    archiveScoreHi, archiveResidualLo, archiveResidualHi, archiveMassUnit, archiveScoreUnit,
    Finset.sum_range_succ, productHi, max_def]

structure ArchiveChargeSegment where
  left : ℕ
  right : ℕ
  width : ℕ

def archiveChargeSegments : List ArchiveChargeSegment :=
  [
    ⟨0, 0, 87983827576471018237732094⟩,
    ⟨8, 0, 15902235752715917679381⟩,
    ⟨32, 0, 39042752355981095463039⟩,
    ⟨64, 0, 1311851152046869605043187⟩,
    ⟨128, 0, 377726264969862181637471⟩,
    ⟨256, 0, 909608059148232900052567⟩,
    ⟨512, 0, 1303263450344337887927138⟩,
    ⟨1024, 0, 3475410905632252480297429⟩,
    ⟨2048, 0, 28738624091431655332300932⟩,
    ⟨4096, 0, 42407414319615110940935731⟩,
    ⟨4096, 1, 10379130486763132655350211⟩,
    ⟨4096, 2, 287424224273899939215787⟩,
    ⟨4096, 4, 10522212548400851703054872⟩,
    ⟨4096, 8, 3698261332634998736319725⟩,
    ⟨4096, 16, 42080121787686318225892838⟩,
    ⟨4096, 32, 124551333270941771366729631⟩,
    ⟨4096, 64, 38166258649321160760521532⟩,
    ⟨4096, 128, 19026242630061319970804440⟩,
    ⟨4096, 256, 9226192008331733431183567⟩,
    ⟨4096, 512, 8608265010239718448655724⟩,
    ⟨4096, 1024, 10513395295568620093741651⟩,
    ⟨4096, 2048, 3152705707687753552977599⟩,
    ⟨4096, 4096, 2381726255175099886480783⟩,
    ⟨4096, 8192, 1451001628000413036940744⟩,
    ⟨4096, 16384, 358024146758762914389757⟩,
    ⟨4096, 32768, 61283921175700206246007⟩,
    ⟨4096, 65536, 124745113857659314644034⟩,
    ⟨4096, 131072, 8362946434726946421945⟩,
    ⟨4096, 262144, 859536564731502770975688⟩,
    ⟨4096, 524288, 1491900910263820486747223⟩,
    ⟨4096, 1048576, 310416560567939489545264⟩,
    ⟨4096, 2097152, 812586559025274885113557⟩,
    ⟨4096, 4194304, 8001011609988930370726⟩,
    ⟨4096, 8388608, 3296608306808026638292⟩,
    ⟨4096, 16777216, 3985180027525083393725⟩,
    ⟨4096, 33554432, 3602695716273277600645⟩,
    ⟨4096, 67108864, 19912173564060211311577⟩,
    ⟨4096, 134217728, 23855146229622829586627⟩,
    ⟨8192, 134217728, 242444816048304583333⟩,
    ⟨16384, 134217728, 96378207301733226480⟩,
    ⟨32768, 134217728, 43737686358539337440⟩,
    ⟨65536, 134217728, 30405133117633706468⟩,
    ⟨131072, 134217728, 16759768205741097536⟩,
    ⟨262144, 134217728, 16540175866103384992⟩,
    ⟨524288, 134217728, 59453685594396031251⟩,
    ⟨1048576, 134217728, 7356103495102775420⟩,
    ⟨2097152, 134217728, 1376719144743061644⟩,
    ⟨4194304, 134217728, 1383941432092524293⟩,
    ⟨8388608, 134217728, 18011484685452427374⟩,
    ⟨8388608, 268435456, 20354598097028246⟩,
    ⟨16777216, 268435456, 22621218004577859⟩,
    ⟨33554432, 268435456, 8495558860774442⟩,
    ⟨33554432, 536870912, 1569586539798000⟩,
    ⟨67108864, 536870912, 239992788347⟩
  ]

def ArchiveChargeIndex := Fin archiveChargeSegments.length
  deriving Fintype

def archiveChargeAt (i : ArchiveChargeIndex) : ArchiveChargeSegment := archiveChargeSegments[i.val]

def archiveChargeLeft (i : ArchiveChargeIndex) : ℕ := (archiveChargeAt i).left

def archiveChargeRight (i : ArchiveChargeIndex) : ℕ := (archiveChargeAt i).right

noncomputable def archiveChargeMass (i : ArchiveChargeIndex) : ℝ :=
  ((archiveChargeAt i).width:ℝ)/archiveMassUnit

def archiveChargeTotalUnits : ℕ := (archiveChargeSegments.map ArchiveChargeSegment.width).sum

def archiveChargeProductUnits : ℕ :=
  (archiveChargeSegments.map (fun row ↦ row.width*(row.left*row.right))).sum

noncomputable def archiveChargeTotal : ℝ := (archiveChargeTotalUnits:ℝ)/archiveMassUnit

def archivedRoundedCharge : ℚ :=
  (archiveChargeTotalUnits:ℚ)*archiveChargeProductUnits / ((archiveMassUnit:ℚ)*archiveScoreUnit)^2

/-- Upward rounding to the next dyadic residual code, with a separate zero bin. -/
def roundedResidual (n : ℕ) : ℕ := if n = 0 then 0 else 2^(Nat.clog 2 n)

theorem le_roundedResidual (n : ℕ) : n ≤ roundedResidual n := by
  unfold roundedResidual
  split
  · rename_i h; simp [h]
  · exact Nat.le_pow_clog (by decide) n

private theorem archiveChargeSegments_pairwise : archiveChargeSegments.Pairwise
    (fun a b ↦ a.left ≤ b.left ∧ a.right ≤ b.right) := by decide

theorem archiveCharge_comonotone (i j : ArchiveChargeIndex)
    (h : archiveChargeLeft i < archiveChargeLeft j) : archiveChargeRight i ≤ archiveChargeRight j := by
  have hp := List.pairwise_iff_getElem.mp archiveChargeSegments_pairwise
  by_cases hij : i.val < j.val
  · exact (hp i.val j.val i.isLt j.isLt hij).2
  · obtain hj | hj := lt_or_eq_of_le (Nat.le_of_not_gt hij)
    · exact False.elim ((not_lt_of_ge (hp j.val i.val j.isLt i.isLt hj).1) h)
    · have he : i = j := Fin.ext hj.symm
      exact False.elim ((lt_irrefl _) (he ▸ h))

private theorem archiveChargeColumns_bounds : ∀ row ∈ archiveChargeSegments,
    row.left ≤ 67108864 ∧ row.right ≤ 536870912 := by
  have h : (archiveChargeSegments.all (fun row ↦ decide
      (row.left ≤ 67108864 ∧ row.right ≤ 536870912))) = true := by decide
  exact fun row hr ↦ of_decide_eq_true (List.all_eq_true.mp h row hr)

theorem archiveCharge_bounds (i : ArchiveChargeIndex) :
    archiveChargeLeft i ≤ 67108864 ∧ archiveChargeRight i ≤ 536870912 :=
  archiveChargeColumns_bounds (archiveChargeAt i) (List.getElem_mem i.isLt)

theorem archiveChargeMass_nonneg (i : ArchiveChargeIndex) : 0 ≤ archiveChargeMass i := by
  unfold archiveChargeMass
  positivity

theorem archiveChargeTotal_eq : totalMass archiveChargeMass = archiveChargeTotal := by
  unfold totalMass archiveChargeMass archiveChargeTotal
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2

private theorem archiveChargeProduct_eq :
    (∑ i, archiveChargeMass i*((archiveChargeLeft i:ℝ)*(archiveChargeRight i:ℝ))) =
      (archiveChargeProductUnits:ℝ)/archiveMassUnit := by
  simp only [archiveChargeMass, archiveChargeLeft, archiveChargeRight, div_mul_eq_mul_div, ← Nat.cast_mul]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2

theorem archivedRoundedCharge_eq :
    ((archiveScoreUnit:ℝ)^2)⁻¹*(archiveChargeTotal *
      ∑ i, archiveChargeMass i*((archiveChargeLeft i:ℝ)*(archiveChargeRight i:ℝ))) =
      (archivedRoundedCharge:ℝ) := by
  rw [archiveChargeProduct_eq]
  simp only [archiveChargeTotal, archivedRoundedCharge, Rat.cast_div, Rat.cast_pow,
    Rat.cast_mul, Rat.cast_natCast]
  ring

private theorem archiveChargeTotalUnits_value : archiveChargeTotalUnits = 454696985081886945097046265 := by decide

private theorem archiveChargeProductUnits_value : archiveChargeProductUnits = 61076572799626915033060472159080448 := by decide

theorem archivedRoundedCharge_bound : archivedRoundedCharge < 278/10000000 := by
  norm_num [archivedRoundedCharge, archiveChargeTotalUnits_value, archiveChargeProductUnits_value, archiveMassUnit, archiveScoreUnit]

theorem archivedRoundedNet_bound :
    (7/100000:ℚ) < archivedOutwardMean - archivedRoundedCharge - archivedHaloAllowance := by
  norm_num [archivedOutwardMean, archivedRoundedCharge, archivedHaloAllowance, archiveChargeTotalUnits_value,
    archiveChargeProductUnits_value, archiveMassUnit, archiveScoreUnit]

#print axioms archivedStageIntervals_outward
#print axioms le_roundedResidual
#print axioms archiveCharge_comonotone
#print axioms archiveCharge_bounds
#print axioms archiveChargeTotal_eq
#print axioms archivedRoundedCharge_eq
#print axioms archivedRoundedCharge_bound
#print axioms archivedRoundedNet_bound

end GoldbachT12.T12
