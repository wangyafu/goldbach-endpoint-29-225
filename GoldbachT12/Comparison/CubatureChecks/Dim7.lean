import GoldbachT12.Comparison.GrundmannMollerSymmetry

namespace GoldbachT12.T12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim7_order1 :
    checkGrundmannMollerSorted 7 1 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim7_order1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim7_order2 :
    checkGrundmannMollerSorted 7 2 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim7_order2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim7_order3 :
    checkGrundmannMollerSorted 7 3 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim7_order3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checkGrundmannMoller_dim7_order4 :
    checkGrundmannMollerSorted 7 4 = true := by decide +kernel

#print axioms checkGrundmannMoller_dim7_order4

end GoldbachT12.T12
