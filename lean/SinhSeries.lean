import BesselConvolution
open scoped PowerSeries
open PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def S : F := C ℚ (1/2)*T*E (-1)
def Ch : F := C ℚ (1/2)*(E 1+E (-1))

lemma der_add (a b:F) : der (a+b)=der a+der b := by
  change (PowerSeries.derivative ℚ) (a+b)=_ 
  rw [map_add]
  rfl
lemma der_sub (a b:F) : der (a-b)=der a-der b := by
  change (PowerSeries.derivative ℚ) (a-b)=_
  rw [map_sub]
  rfl
lemma der_C (q:ℚ) : der (C ℚ q)=0 := PowerSeries.derivativeFun_C q
lemma X_der : der (X:F)=1 := PowerSeries.derivative_X
lemma der_C_mul (q:ℚ) (p:F) : der (C ℚ q*p)=C ℚ q*der p := by
  rw [der_mul,der_C,mul_zero,add_zero]

lemma S_const : constantCoeff ℚ S=1 := by
  have h:constantCoeff ℚ (E (-1))=1 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_E]; norm_num
  rw [S,map_mul,map_mul,constantCoeff_C,T_const,h]
  norm_num

lemma X_S : (X:F)*S=C ℚ (1/2)*(E 1-E (-1)) := by
  unfold S
  calc
    _=C ℚ (1/2)*(X*T)*E (-1) := by ring
    _=_ := by rw [X_mul_T,mul_assoc,sub_mul,E_mul,one_mul]; norm_num

lemma X_S_der : (X:F)*der S=Ch-S := by
  have h:=congrArg der X_S
  change der (X*S)=der (C ℚ (1/2)*(E 1-E (-1))) at h
  rw [der_mul,X_der,mul_one,der_C_mul,der_sub,der_E,der_E] at h
  rw [map_one,map_neg,map_one,one_mul,neg_mul,one_mul,sub_neg_eq_add] at h
  rw [Ch,←h]
  ring

lemma Ch_der : der Ch=(X:F)*S := by
  rw [Ch,der_C_mul,der_add,der_E,der_E,map_one,map_neg,map_one,one_mul,neg_mul,one_mul,X_S]
  ring

lemma X2_S_der2 : (X:F)^2*der (der S)=X^2*S-2*(Ch-S) := by
  have h:=congrArg der X_S_der
  change der (X*der S)=der (Ch-S) at h
  rw [der_mul,X_der,mul_one,der_sub,Ch_der] at h
  have hh : X*der (der S)=X*S-2*der S := by calc
    _ = (X*der (der S)+der S)-der S := by ring
    _ = _ := by rw [h];ring
  calc
    _ = X*(X*der (der S)) := by ring
    _ = _ := by rw [hh,mul_sub,show X*(2*der S)=2*(X*der S) by ring,X_S_der];ring

lemma Ch_square : Ch^2-(X:F)^2*S^2=1 := by
  have hE : E 1*E (-1)=1 := by rw [E_mul]; norm_num [E_zero]
  rw [show (X:F)^2*S^2=(X*S)^2 by ring,X_S,Ch]
  calc
    _ = (4*(C ℚ (1/2))^2)*(E 1*E (-1)) := by ring
    _ = _ := by rw [hE,mul_one,←map_pow,show (4:F)=C ℚ 4 by norm_num [map_ofNat],←map_mul]; norm_num

theorem S_G (N:ℕ) : S^N * G N=1 := by
  unfold S G
  rw [mul_pow,mul_pow]
  have hE:E (-1)^N*E N=1 := by rw [E_pow,E_mul]; rw [show (N:ℚ)*(-1)+(N:ℚ)=0 by ring,E_zero]
  have hT:T^N*T⁻¹^N=1 := by
    rw [←mul_pow,PowerSeries.mul_inv_cancel T (by rw [T_const];norm_num),one_pow]
  have hC:(C ℚ (1/2))^N*C ℚ ((2:ℚ)^N)=1 := by
    rw [←map_pow,←map_mul,←mul_pow]
    norm_num
  calc
    _ = ((C ℚ (1/2))^N*C ℚ ((2:ℚ)^N))*(T^N*T⁻¹^N)*(E (-1)^N*E N) := by ring
    _ = _ := by rw [hC,hT,hE];simp

theorem phi_H (N l:ℕ) : Phi N l=S^N*H N l := by
  rw [H,←mul_assoc,S_G,one_mul]

#print axioms X2_S_der2
#print axioms Ch_square
#print axioms S_G
end
end VenezianoEndpoints.PS
