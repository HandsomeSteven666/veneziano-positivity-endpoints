import Unconditional
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- The type-I endpoint is positive, is inside the amplitude's normalization
domain, satisfies every partial wave, and has a vanishing N=5 spin-zero wave. -/
theorem typeI_exact_attainment (D:ℕ) (hD:validDim D) :
    0<1/bRatio D ∧ 0<1-(1/bRatio D)*W2Z/W0Z ∧
    (∀ N l,0≤typeI (realCoeffs D) W0Z W2Z (1/bRatio D) N l) ∧
    typeI (realCoeffs D) W0Z W2Z (1/bRatio D) 5 0=0 := by
  have hb:0<bRatio D := by linarith [(table_bounds D hD).2.1]
  have hd:0<1-(1/bRatio D)*W2Z/W0Z := typeI_defined_at_endpoint D hD _ _ _ actual_zeta_box
  refine ⟨by positivity,hd,(endpoint_typeI D hD _ (by positivity) (ne_of_gt hd)).mpr le_rfl,?_⟩
  have hs:=actual_saturation D hD
  unfold Saturates at hs
  unfold typeI
  rw [hs.2.2]
  rw [show 1/bRatio D*(bRatio D*realCoeffs D 0 5 0)=realCoeffs D 0 5 0 by field_simp [ne_of_gt hb],sub_self,zero_div]

/-- The type-II endpoint is positive, satisfies all partial waves, and
attains equality in the identical N=5 spin-zero coefficient. -/
theorem typeII_exact_attainment (D:ℕ) (hD:validDim D) :
    0<1/(kappaZ+bRatio D-lambdaZ*aRatio D) ∧
    (∀ N l,0≤typeII (realCoeffs D) lambdaZ kappaZ (1/(kappaZ+bRatio D-lambdaZ*aRatio D)) N l) ∧
    typeII (realCoeffs D) lambdaZ kappaZ (1/(kappaZ+bRatio D-lambdaZ*aRatio D)) 5 0=0 := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  obtain ⟨hw0,hw2,hd,hl,hl',hk⟩ := normalization_bounds _ _ _ actual_zeta_box
  have hd : 0<kappaZ+bRatio D-lambdaZ*aRatio D := by
    unfold lower at hL
    unfold kappaZ lambdaZ
    nlinarith [mul_pos (sub_pos.mpr hl') ha]
  refine ⟨by positivity,(endpoint_typeII D hD _ (by positivity)).mpr le_rfl,?_⟩
  have hs:=actual_saturation D hD
  unfold Saturates at hs
  unfold typeII
  rw [hs.2.1,hs.2.2]
  field_simp [ne_of_gt hd]
  ring

#print axioms typeI_exact_attainment
#print axioms typeII_exact_attainment
end
end VenezianoEndpoints
