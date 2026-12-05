import GoldbachT12.Comparison.GrundmannMollerSymmetry

namespace GoldbachT12.T12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim2_order1 :
    checkGrundmannMollerSorted 2 1 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim2_order1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim2_order2 :
    checkGrundmannMollerSorted 2 2 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim2_order2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim2_order3 :
    checkGrundmannMollerSorted 2 3 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim2_order3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim2_order4 :
    checkGrundmannMollerSorted 2 4 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim2_order4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim2_order5 :
    checkGrundmannMollerSorted 2 5 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim2_order5

end GoldbachT12.T12
