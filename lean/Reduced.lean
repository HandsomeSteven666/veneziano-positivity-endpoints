import Final
import Nilpotent

namespace VenezianoEndpoints
noncomputable section

/-- Only two unresolved source theorems are now needed: Eq.35 and the
nonnegative Gegenbauer connection formula. All other manuscript
dependencies, including ordinary Veneziano positivity conditional on Eq.35,
are derived internally. -/
theorem source_inputs_reduced (heq : eq35Input) (hconn : connectionInput) : SourceInputs :=
  ⟨base_from_eq35 heq,heq,delta_preservation,hconn⟩

theorem reduced_typeI (heq : eq35Input) (hconn : connectionInput)
    (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤1/bRatio D :=
  manuscript_typeI (source_inputs_reduced heq hconn) D hD ε he hdefined

theorem reduced_typeII (heq : eq35Input) (hconn : connectionInput)
    (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε) :
    (∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+bRatio D-lambdaZ*aRatio D) :=
  manuscript_typeII (source_inputs_reduced heq hconn) D hD ε he

theorem reduced_commonI (heq : eq35Input) (hconn : connectionInput)
    (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ D, validDim D → ∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤14/33 :=
  manuscript_commonI (source_inputs_reduced heq hconn) ε he hdefined

theorem reduced_commonII (heq : eq35Input) (hconn : connectionInput)
    (ε : ℝ) (he : 0≤ε) :
    (∀ D, validDim D → ∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
    ε≤1/(kappaZ+33/14-(22/3)*lambdaZ) :=
  manuscript_commonII (source_inputs_reduced heq hconn) ε he

#print axioms reduced_typeI
#print axioms reduced_typeII
#print axioms reduced_commonI
#print axioms reduced_commonII
end
end VenezianoEndpoints
