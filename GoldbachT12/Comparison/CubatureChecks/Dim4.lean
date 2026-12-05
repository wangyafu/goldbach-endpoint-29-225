import GoldbachT12.Comparison.GrundmannMollerSymmetry

namespace GoldbachT12.T12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim4_order1 :
    checkGrundmannMollerSorted 4 1 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim4_order1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim4_order2 :
    checkGrundmannMollerSorted 4 2 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim4_order2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim4_order3 :
    checkGrundmannMollerSorted 4 3 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim4_order3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim4_order4 :
    checkGrundmannMollerSorted 4 4 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim4_order4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim4_order5 :
    checkGrundmannMollerSorted 4 5 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim4_order5

end GoldbachT12.T12
