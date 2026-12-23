import Appendix

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- WWZ Appendix A.2 estimates (86)--(90), conditional on the preceding
recurrence remainder and Cauchy--Schwarz bounds (85),(89).
This theorem supplies the final uniform numerical inequality, not the
unverified contour/recurrence representation of physical coefficients. -/
theorem uniform_algebra (L ell N R y q H S : ℝ)
    (hL : 3 ≤ L) (hell : 0 ≤ ell) (hN : N=ell+2*L+1)
    (hR : 0 ≤ R) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hQ : q ≤ (3/2)*Real.sqrt (R*y))
    (hH : H=C1 L ell*q+C3 L ell*y+R)
    (hS : S≤q+(1/3+C2 L ell)*y+N*R) : S≤64*N*H := by
  obtain ⟨hC3,hC1,hC2⟩ := appendix_C_bounds L ell hL hell
  have hL0 : 0 < L := by linarith
  have hC30 : 0 < C3 L ell := lt_trans (by positivity) hC3
  have hsC3 : 0 ≤ Real.sqrt (C3 L ell) := Real.sqrt_nonneg _
  have hC1abs : |C1 L ell| ≤ Real.sqrt (C3 L ell) := by
    apply (Real.le_sqrt (abs_nonneg _) hC30.le).2
    simpa only [sq_abs] using hC1.le
  have hC1neg : -Real.sqrt (C3 L ell) ≤ C1 L ell := (abs_le.mp hC1abs).1
  have hroot :
      Real.sqrt (C3 L ell)*Real.sqrt (R*y) =
        Real.sqrt R*Real.sqrt (C3 L ell*y) := by
    rw [←Real.sqrt_mul hC30.le,show C3 L ell*(R*y)=R*(C3 L ell*y) by ring,Real.sqrt_mul hR]
  have hAMGM : 2*(Real.sqrt R*Real.sqrt (C3 L ell*y)) ≤ R+C3 L ell*y := by
    have h1 := Real.sq_sqrt hR
    have h2 := Real.sq_sqrt (mul_nonneg hC30.le hy)
    nlinarith [sq_nonneg (Real.sqrt R-Real.sqrt (C3 L ell*y))]
  have hqC : Real.sqrt (C3 L ell)*q ≤ (3/4)*(R+C3 L ell*y) := by
    calc
      _ ≤ Real.sqrt (C3 L ell)*((3/2)*Real.sqrt (R*y)) :=
        mul_le_mul_of_nonneg_left hQ hsC3
      _ = (3/2)*(Real.sqrt R*Real.sqrt (C3 L ell*y)) := by rw [←hroot]; ring
      _ ≤ _ := by linarith
  have hlow : (1/4)*(R+C3 L ell*y) ≤ H := by
    have hg := mul_le_mul_of_nonneg_right hC1neg hq
    nlinarith
  have hH0 : 0 ≤ H := le_trans (by positivity) hlow
  have hRb : R ≤ 4*H := by nlinarith [mul_nonneg hC30.le hy]
  have hyb : C3 L ell*y ≤ 4*H := by linarith
  have hsq : 1/(6*L) ≤ Real.sqrt (C3 L ell) := by
    apply (Real.le_sqrt (by positivity) hC30.le).2
    calc
      (1/(6*L))^2 = 1/(36*L^2) := by field_simp; ring
      _ ≤ 1/(36*L) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      _ ≤ C3 L ell := hC3.le
  have hqbound : q ≤ 18*L*H := by
    have h1 := mul_le_mul_of_nonneg_right hsq hq
    have h2 : (1/(6*L))*q ≤ 3*H := h1.trans (by linarith)
    have h3 := (div_le_iff₀ (by positivity : 0<6*L)).mp (by simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h2 : q/(6*L) ≤ 3*H)
    nlinarith
  have hybound : y ≤ 144*L*H := by
    have h1 := (mul_le_mul_of_nonneg_right hC3.le hy).trans hyb
    have h2 := (div_le_iff₀ (by positivity : 0<36*L)).mp (by simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h1 : y/(36*L)≤4*H)
    nlinarith
  have hC2y : C2 L ell*y ≤ 160*H := by
    have h := mul_le_mul_of_nonneg_right hC2.le hy
    nlinarith
  have hN0 : 0≤N := by linarith
  have hNR : N*R≤4*N*H := by nlinarith [mul_le_mul_of_nonneg_left hRb hN0]
  have hS' : S≤(66*L+160+4*N)*H := by nlinarith
  have hlast : 66*L+160+4*N≤64*N := by linarith
  exact hS'.trans (mul_le_mul_of_nonneg_right hlast hH0)

#print axioms uniform_algebra
end
end VenezianoEndpoints
