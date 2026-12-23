import Audit
import Difference

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem source_sharpI (D : ℕ) (hD : validDim D) (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : BasePositive (realCoeffs D))
    (heq : eq35Input) (hpres : deltaPreservesInput) (hconn : connectionInput)
    (he : 0 ≤ ε) (hdefined : 1-ε*W2 z2 z4/W0 z4 ≠ 0) :
    (∀ N l, 0 ≤ typeI (realCoeffs D) (W0 z4) (W2 z2 z4) ε N l) ↔
    ε ≤ 1/bRatio D :=
  sharpI D hD z2 z3 z4 ε hzeta hpos
    (tail_from_source D hD heq hpres hconn double_delta_identity) he hdefined

theorem source_sharpII (D : ℕ) (hD : validDim D) (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : BasePositive (realCoeffs D))
    (heq : eq35Input) (hpres : deltaPreservesInput) (hconn : connectionInput)
    (he : 0 ≤ ε) :
    (∀ N l, 0 ≤ typeII (realCoeffs D) (lambda z2 z3 z4) (kappa z2 z3 z4) ε N l) ↔
    ε ≤ 1/(kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D) :=
  sharpII D hD z2 z3 z4 ε hzeta hpos
    (tail_from_source D hD heq hpres hconn double_delta_identity) he

theorem source_commonI (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : ∀ D, validDim D → BasePositive (realCoeffs D))
    (heq : eq35Input) (hpres : deltaPreservesInput) (hconn : connectionInput)
    (he : 0 ≤ ε) (hdefined : 1-ε*W2 z2 z4/W0 z4 ≠ 0) :
    (∀ D, validDim D → ∀ N l, 0 ≤ typeI (realCoeffs D) (W0 z4) (W2 z2 z4) ε N l) ↔
    ε ≤ 14/33 := by
  constructor
  · intro h
    have hD : validDim 10 := by norm_num [validDim]
    have hh := (source_sharpI 10 hD z2 z3 z4 ε hzeta (hpos 10 hD) heq hpres hconn he hdefined).mp (h 10 hD)
    norm_num [bRatio] at hh ⊢
    exact hh
  · intro h D hD
    exact (source_sharpI D hD z2 z3 z4 ε hzeta (hpos D hD) heq hpres hconn he hdefined).mpr
      (h.trans (typeI_common D hD))

theorem source_commonII (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : ∀ D, validDim D → BasePositive (realCoeffs D))
    (heq : eq35Input) (hpres : deltaPreservesInput) (hconn : connectionInput)
    (he : 0 ≤ ε) :
    (∀ D, validDim D → ∀ N l, 0 ≤ typeII (realCoeffs D) (lambda z2 z3 z4) (kappa z2 z3 z4) ε N l) ↔
    ε ≤ 1/(kappa z2 z3 z4+33/14-(22/3)*lambda z2 z3 z4) := by
  obtain ⟨hw0,hw2,hden,hl,hl',hk⟩ := normalization_bounds z2 z3 z4 hzeta
  constructor
  · intro h
    have hD : validDim 10 := by norm_num [validDim]
    have hh := (source_sharpII 10 hD z2 z3 z4 ε hzeta (hpos 10 hD) heq hpres hconn he).mp (h 10 hD)
    norm_num [bRatio,aRatio] at hh ⊢
    simpa only [mul_comm (lambda z2 z3 z4)] using hh
  · intro h D hD
    obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
    have hd : 0 < kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D := by
      unfold lower at hL
      nlinarith [mul_pos (sub_pos.mpr hl') ha]
    have hcomp := typeII_common_den D hD _ hl hl'
    have hco : kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D ≤
        kappa z2 z3 z4+33/14-(22/3)*lambda z2 z3 z4 := by linarith
    exact (source_sharpII D hD z2 z3 z4 ε hzeta (hpos D hD) heq hpres hconn he).mpr
      (h.trans (one_div_le_one_div_of_le hd hco))

#print axioms source_sharpI
#print axioms source_sharpII
#print axioms source_commonI
#print axioms source_commonII
end
end VenezianoEndpoints
