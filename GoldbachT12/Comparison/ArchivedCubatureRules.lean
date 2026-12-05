import GoldbachT12.Comparison.CubatureChecks.Dim1
import GoldbachT12.Comparison.CubatureChecks.Dim2
import GoldbachT12.Comparison.CubatureChecks.Dim3
import GoldbachT12.Comparison.CubatureChecks.Dim4
import GoldbachT12.Comparison.CubatureChecks.Dim5
import GoldbachT12.Comparison.CubatureChecks.Dim5Order5
import GoldbachT12.Comparison.CubatureChecks.Dim6
import GoldbachT12.Comparison.CubatureChecks.Dim6Order5
import GoldbachT12.Comparison.CubatureChecks.Dim7
import GoldbachT12.Comparison.CubatureChecks.Dim7Order5

/-! Exactness certificates for the dimensions and orders used in the T12 archive. -/

namespace GoldbachT12.T12

/-- The locked archive uses one to seven integration coordinates and orders one to five. -/
theorem archivedGrundmannMoller_moments {n s : ℕ}
    (hn : 1 ≤ n) (hnMax : n ≤ 7) (hs : 1 ≤ s) (hsMax : s ≤ 5) :
    checkSimplexMoments (grundmannMollerNodes n s) (2*s+1) = true := by
  apply checkGrundmannMollerSorted_sound
  have hd : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  have ho : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact checkGrundmannMoller_dim1_order1
  · exact checkGrundmannMoller_dim1_order2
  · exact checkGrundmannMoller_dim1_order3
  · exact checkGrundmannMoller_dim1_order4
  · exact checkGrundmannMoller_dim1_order5
  · exact checkGrundmannMoller_dim2_order1
  · exact checkGrundmannMoller_dim2_order2
  · exact checkGrundmannMoller_dim2_order3
  · exact checkGrundmannMoller_dim2_order4
  · exact checkGrundmannMoller_dim2_order5
  · exact checkGrundmannMoller_dim3_order1
  · exact checkGrundmannMoller_dim3_order2
  · exact checkGrundmannMoller_dim3_order3
  · exact checkGrundmannMoller_dim3_order4
  · exact checkGrundmannMoller_dim3_order5
  · exact checkGrundmannMoller_dim4_order1
  · exact checkGrundmannMoller_dim4_order2
  · exact checkGrundmannMoller_dim4_order3
  · exact checkGrundmannMoller_dim4_order4
  · exact checkGrundmannMoller_dim4_order5
  · exact checkGrundmannMoller_dim5_order1
  · exact checkGrundmannMoller_dim5_order2
  · exact checkGrundmannMoller_dim5_order3
  · exact checkGrundmannMoller_dim5_order4
  · exact checkGrundmannMoller_dim5_order5
  · exact checkGrundmannMoller_dim6_order1
  · exact checkGrundmannMoller_dim6_order2
  · exact checkGrundmannMoller_dim6_order3
  · exact checkGrundmannMoller_dim6_order4
  · exact checkGrundmannMoller_dim6_order5
  · exact checkGrundmannMoller_dim7_order1
  · exact checkGrundmannMoller_dim7_order2
  · exact checkGrundmannMoller_dim7_order3
  · exact checkGrundmannMoller_dim7_order4
  · exact checkGrundmannMoller_dim7_order5

#print axioms archivedGrundmannMoller_moments

end GoldbachT12.T12
