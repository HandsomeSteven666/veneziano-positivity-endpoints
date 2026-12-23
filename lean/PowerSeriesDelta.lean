import PowerSeriesIdentity
open scoped PowerSeries
open PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

theorem delta_factor : E 2+E (-2)-2 = E (-2)*(X:F)^2*T^2 := by
  have h:E (-2)*E 2=1 := by rw [E_mul]; norm_num [E_zero]
  calc
    _ = E (-2)*(E 2-1)^2 := by
      calc
        _ = E (-2)*(E 2)^2 - 2*(E (-2)*E 2)+E (-2) := by
          rw [pow_two,←mul_assoc,h,one_mul]; ring
        _ = _ := by ring
    _ = _ := by rw [←X_mul_T]; ring

theorem G_delta (N:ℕ) :
    G (N+2)*(E 2+E (-2)-2) = C ℚ 4*(X:F)^2*G N := by
  rw [delta_factor,G,G,pow_add,map_mul,pow_add]
  have ht : T⁻¹^2*T^2=1 := by
    rw [←mul_pow,mul_comm T⁻¹ T,PowerSeries.mul_inv_cancel T (by rw [T_const]; norm_num)]; simp
  have he : E ((N+2:ℕ):ℚ)*E (-2)=E N := by rw [E_mul]; congr 1; push_cast; ring
  have hC : C ℚ ((2:ℚ)^2)=C ℚ 4 := by norm_num
  rw [hC]
  calc
    _ = C ℚ 4*(X:F)^2*(C ℚ (2^N)*T⁻¹^N*(T⁻¹^2*T^2)*(E ((N+2:ℕ):ℚ)*E (-2))) := by ring
    _ = _ := by rw [ht,he,mul_one]

#print axioms G_delta
end
end VenezianoEndpoints.PS
