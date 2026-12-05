import GoldbachT12.Interfaces
import Main

/-! The all-moduli Dirichlet results from the pinned `grh-compact` sources. -/

namespace GoldbachT12.B1

theorem upstream_dirichletGRHInput : DirichletGRHInput where
  zerosOnLine := LFunction_eq_zero_re
  nonvanishingRightOfHalf := LFunction_ne_zero_of_half_lt_re

#print axioms LFunction_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms upstream_dirichletGRHInput

end GoldbachT12.B1
