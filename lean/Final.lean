import FromSource
import BasePos
import ZetaActual
import RecurrenceAlgebra

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- Exactly the unresolved source AA inputs, not extra axioms:
ordinary D10 Veneziano positivity, Eq.35, central-difference preservation,
and positive connection to lower dimensions. -/
structure SourceInputs : Prop where
  base : baseVenezianoInput
  eq35 : eq35Input
  preserve : deltaPreservesInput
  connection : connectionInput

def lambdaZ : ℝ := lambda (zetaVal 2) (zetaVal 3) (zetaVal 4)
def kappaZ : ℝ := kappa (zetaVal 2) (zetaVal 3) (zetaVal 4)
def W0Z : ℝ := W0 (zetaVal 4)
def W2Z : ℝ := W2 (zetaVal 2) (zetaVal 4)

theorem manuscript_typeI (src : SourceInputs) (D : ℕ) (hD : validDim D)
    (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤1/bRatio D :=
  source_sharpI D hD _ _ _ ε actual_zeta_box
    (source_base_positive D hD src.base src.preserve src.connection)
    src.eq35 src.preserve src.connection he hdefined

theorem manuscript_typeII (src : SourceInputs) (D : ℕ) (hD : validDim D)
    (ε : ℝ) (he : 0≤ε) :
    (∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+bRatio D-lambdaZ*aRatio D) :=
  source_sharpII D hD _ _ _ ε actual_zeta_box
    (source_base_positive D hD src.base src.preserve src.connection)
    src.eq35 src.preserve src.connection he

theorem manuscript_commonI (src : SourceInputs) (ε : ℝ) (he : 0≤ε)
    (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ D, validDim D → ∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤14/33 :=
  source_commonI _ _ _ ε actual_zeta_box
    (fun D hD => source_base_positive D hD src.base src.preserve src.connection)
    src.eq35 src.preserve src.connection he hdefined

theorem manuscript_commonII (src : SourceInputs) (ε : ℝ) (he : 0≤ε) :
    (∀ D, validDim D → ∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+33/14-(22/3)*lambdaZ) :=
  source_commonII _ _ _ ε actual_zeta_box
    (fun D hD => source_base_positive D hD src.base src.preserve src.connection)
    src.eq35 src.preserve src.connection he

#print axioms manuscript_typeI
#print axioms manuscript_typeII
#print axioms manuscript_commonI
#print axioms manuscript_commonII
end
end VenezianoEndpoints
