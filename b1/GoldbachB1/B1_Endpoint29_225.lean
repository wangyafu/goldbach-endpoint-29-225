import GoldbachB1.DS6CompactEnergy
import GoldbachB1.GRHBridge

/-! The exact `29/225` sum endpoint, including both counting bounds and the
two growing-order energy estimates in `Endpoint.SumEndpoint`. -/

namespace GoldbachT12.B1

theorem endpoint_29_225 : Endpoint.SumEndpoint (29 / 225) :=
  compact225_sumEndpoint_of_zerosOnLine upstream_dirichletGRHInput.zerosOnLine

#print axioms endpoint_29_225

end GoldbachT12.B1
