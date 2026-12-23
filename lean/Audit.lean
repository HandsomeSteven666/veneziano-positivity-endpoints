import Bridge
import Support
import Constants
import Cert4
import Cert5
import Cert6
import Cert7
import Cert8
import Cert9
import Cert10

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem all_finite_checks (D N : ℕ) (hD : validDim D)
    (hN : 5 ≤ N) (hc : N ≤ cutoff D) : checkLevel D N=true := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [cutoff] at hc
  · exact certificate4 N hN hc
  · exact certificate5 N hN hc
  · exact certificate6 N hN hc
  · exact certificate7 N hN hc
  · exact certificate8 N hN hc
  · exact certificate9 N hN hc
  · exact certificate10 N hN hc

/-- Sharp endpoint for actual coefficient vectors, conditional ONLY on the
source all-level positivity and derived tail inputs and the zeta enclosures.
The finite comparisons and support are independently proved in this project. -/
theorem sharpI (D : ℕ) (hD : validDim D) (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : BasePositive (realCoeffs D)) (ht : TailInput (realCoeffs D))
    (he : 0 ≤ ε) (hdefined : 1-ε*W2 z2 z4/W0 z4 ≠ 0) :
    (∀ N l, 0 ≤ typeI (realCoeffs D) (W0 z4) (W2 z2 z4) ε N l) ↔
    ε ≤ 1/bRatio D := by
  obtain ⟨hw0,hw2,hd,hl,hl',hk⟩ := normalization_bounds z2 z3 z4 hzeta
  exact actual_endpointI D hD hpos (inactive_actual D hD.1)
    (fun N hN hc => all_finite_checks D N hD hN hc)
    ht _ _ _ hw0 hw2 he hdefined

theorem sharpII (D : ℕ) (hD : validDim D) (z2 z3 z4 ε : ℝ)
    (hzeta : ZetaBox z2 z3 z4)
    (hpos : BasePositive (realCoeffs D)) (ht : TailInput (realCoeffs D)) (he : 0 ≤ ε) :
    (∀ N l, 0 ≤ typeII (realCoeffs D) (lambda z2 z3 z4) (kappa z2 z3 z4) ε N l) ↔
    ε ≤ 1/(kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D) := by
  obtain ⟨hw0,hw2,hd,hl,hl',hk⟩ := normalization_bounds z2 z3 z4 hzeta
  exact actual_endpointII D hD hpos (inactive_actual D hD.1)
    (fun N hN hc => all_finite_checks D N hD hN hc)
    ht _ _ _ hl hl' hk he

theorem typeI_defined_at_endpoint (D : ℕ) (hD : validDim D) (z2 z3 z4 : ℝ)
    (hzeta : ZetaBox z2 z3 z4) :
    0 < 1-(1/bRatio D)*W2 z2 z4/W0 z4 := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  obtain ⟨hw0,hw2,hd,hl,hl',hk⟩ := normalization_bounds z2 z3 z4 hzeta
  have hb0 : 0 < bRatio D := by linarith
  have hb' : (1:ℝ)/bRatio D ≤ 133 := by
    apply (div_le_iff₀ hb0).2
    linarith
  have hnum : (1/bRatio D)*W2 z2 z4 ≤ 133/1000 := by
    calc
      _ ≤ (1/bRatio D)*(1/1000) := mul_le_mul_of_nonneg_left hw2.le (by positivity)
      _ ≤ _ := by linarith
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by linarith : 0 < W0 z4)).2
  linarith

theorem typeI_attained (D : ℕ) (hD : validDim D) (z2 z3 z4 : ℝ)
    (hzeta : ZetaBox z2 z3 z4) (hpos : BasePositive (realCoeffs D)) (ht : TailInput (realCoeffs D)) :
    ∀ N l, 0 ≤ typeI (realCoeffs D) (W0 z4) (W2 z2 z4) (1/bRatio D) N l := by
  have hb := (table_bounds D hD).2.1
  have hb0 : 0 < bRatio D := by linarith
  exact (sharpI D hD z2 z3 z4 (1/bRatio D) hzeta hpos ht (by positivity)
    (ne_of_gt (typeI_defined_at_endpoint D hD z2 z3 z4 hzeta))).mpr le_rfl

theorem typeII_attained (D : ℕ) (hD : validDim D) (z2 z3 z4 : ℝ)
    (hzeta : ZetaBox z2 z3 z4) (hpos : BasePositive (realCoeffs D)) (ht : TailInput (realCoeffs D)) :
    ∀ N l, 0 ≤ typeII (realCoeffs D) (lambda z2 z3 z4) (kappa z2 z3 z4)
      (1/(kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D)) N l := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  obtain ⟨hw0,hw2,hd,hl,hl',hk⟩ := normalization_bounds z2 z3 z4 hzeta
  have hden : 0 < kappa z2 z3 z4+bRatio D-lambda z2 z3 z4*aRatio D := by
    unfold lower at hL
    nlinarith [mul_pos (sub_pos.mpr hl') ha]
  exact (sharpII D hD z2 z3 z4 _ hzeta hpos ht (by positivity)).mpr le_rfl

theorem typeI_common (D : ℕ) (hD : validDim D) : 14/33 ≤ 1/bRatio D := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [bRatio]

theorem typeII_common_den (D : ℕ) (hD : validDim D) (lam : ℝ)
    (hl : 0 < lam) (hl' : lam < 3/1000) :
    bRatio D-lam*aRatio D ≤ 33/14-lam*(22/3) := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [aRatio,bRatio] <;> linarith

#print axioms all_finite_checks
#print axioms sharpI
#print axioms sharpII
#print axioms typeI_attained
#print axioms typeII_attained
#print axioms typeI_common
#print axioms typeII_common_den
end
end VenezianoEndpoints
