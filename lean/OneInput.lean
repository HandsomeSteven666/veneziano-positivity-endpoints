import Reduced
import ConnGlobal
import Eq35Bridge

namespace VenezianoEndpoints
noncomputable section

/-- All mathematics of the endpoint improvement, all zeta values, all
finite coefficient checks, the complete Appendix A.2 recurrence bound,
the positive cone maps and the source Eq.35 reduction are verified. The
only explicit remaining input is the source A.1 exact coefficient
representation, which has not been independently formalized here. -/
theorem endpoint_typeI_one_input (hrep : recurrenceRepresentationInput)
    (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤1/bRatio D :=
  reduced_typeI (eq35_from_representation hrep) connection_preservation D hD ε he hdefined

theorem endpoint_typeII_one_input (hrep : recurrenceRepresentationInput)
    (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε) :
    (∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+bRatio D-lambdaZ*aRatio D) :=
  reduced_typeII (eq35_from_representation hrep) connection_preservation D hD ε he

theorem endpoint_commonI_one_input (hrep : recurrenceRepresentationInput)
    (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ D, validDim D → ∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤14/33 :=
  reduced_commonI (eq35_from_representation hrep) connection_preservation ε he hdefined

theorem endpoint_commonII_one_input (hrep : recurrenceRepresentationInput)
    (ε : ℝ) (he : 0≤ε) :
    (∀ D, validDim D → ∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+33/14-(22/3)*lambdaZ) :=
  reduced_commonII (eq35_from_representation hrep) connection_preservation ε he

#print axioms endpoint_typeI_one_input
#print axioms endpoint_typeII_one_input
#print axioms endpoint_commonI_one_input
#print axioms endpoint_commonII_one_input
end
end VenezianoEndpoints
