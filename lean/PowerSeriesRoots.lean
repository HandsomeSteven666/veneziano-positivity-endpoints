import PowerSeriesCore
open scoped PowerSeries
open PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

lemma T_cancel (d:ℕ) : T*T⁻¹^(d+1)=T⁻¹^d := by
  have hT : constantCoeff ℚ T≠0 := by rw [T_const]; norm_num
  rw [pow_succ]
  calc
    _ = (T*T⁻¹)*T⁻¹^d := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel T hT,one_mul]

/-- Every integer root is proved by a formal power series induction rather
than a contour-integral substitution. -/
theorem root_band (k d:ℕ) (hk:0<k) (hkd:k≤d) :
    coeff ℚ d (E 2^k*T⁻¹^(d+1))=0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases hk0:k=0
    · subst k
      simpa using root_coefficient_zero d (by omega)
    · have he:E 2=1+(X:F)*T := by rw [X_mul_T]; ring
      have hfirst : E 2^(k+1)*T⁻¹^(d+1) =
            E 2^k*T⁻¹^(d+1)+(X:F)*(E 2^k*(T*T⁻¹^(d+1))) := by
        rw [pow_succ (E 2) k]
        conv_lhs => rw [show E 2^k*E 2*T⁻¹^(d+1)=E 2^k*(1+X*T)*T⁻¹^(d+1) by rw [←he]]
        ring
      rw [hfirst,T_cancel,map_add,ih d (by omega) (by omega),zero_add]
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:d≠0)
      rw [show (X:F)=X^1 by simp]
      change coeff ℚ (d+1) (X^1*(E 2^k*T⁻¹^(d+1)))=0
      rw [coeff_X_pow_mul]
      exact ih d (by omega) (by omega)

#print axioms root_band
end
end VenezianoEndpoints.PS
