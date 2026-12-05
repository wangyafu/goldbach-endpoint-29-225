import GoldbachT12.Comparison.GrundmannMollerSymmetry

namespace GoldbachT12.T12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim6_order5 :
    checkGrundmannMollerSorted 6 5 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim6_order5

end GoldbachT12.T12
