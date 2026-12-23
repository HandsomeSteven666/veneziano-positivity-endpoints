import SinhSeries
import BesselDelta
open scoped PowerSeries BigOperators
open Finset PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

lemma X2_S2 : (X:F)^2*S^2=C ℚ (1/4)*V := by
  have h:=delta_factor
  unfold S
  calc
    _ = C ℚ (1/2)^2*(E (-1)^2*(X*T)^2) := by ring
    _ = _ := by
      rw [E_pow,←map_pow]
      norm_num
      rw [V,delta_factor]
      ring

lemma X_SCh : (X:F)*S*Ch=C ℚ (1/4)*(E 2-E (-2)) := by
  rw [X_S,Ch]
  calc
    _ = C ℚ (1/2)^2*(E 1^2-E (-1)^2) := by ring
    _ = _ := by rw [E_pow,E_pow,←map_pow]; norm_num

lemma S2_even (r:ℕ) : coeff ℚ (2*r) (S^2)=vQ (r+1) := by
  have h:=congrArg (coeff ℚ (2*(r+1))) X2_S2
  rw [show 2*(r+1)=2*r+2 by omega,coeff_X_pow_mul,coeff_C_mul,show 2*r+2=2*(r+1) by omega,V_even _ (by omega)] at h
  linarith

lemma S2_odd (r:ℕ) : coeff ℚ (2*r+1) (S^2)=0 := by
  have h:=congrArg (coeff ℚ (2*(r+1)+1)) X2_S2
  rw [show 2*(r+1)+1=(2*r+1)+2 by omega,coeff_X_pow_mul,coeff_C_mul,show 2*r+1+2=2*(r+1)+1 by omega,V_odd] at h
  linarith

lemma SCh_even (r:ℕ) : coeff ℚ (2*r) (S*Ch)=((r:ℚ)+1)*vQ (r+1) := by
  have h:=congrArg (coeff ℚ (2*r+1)) X_SCh
  rw [mul_assoc,show (X:F)=X^1 by simp,coeff_X_pow_mul,coeff_C_mul,map_sub,coeff_E,coeff_E,neg_pow,pow_succ (-1:ℚ),
    show (-1:ℚ)^(2*r)=1 by rw [pow_mul];norm_num] at h
  rw [h]
  unfold vQ
  conv_rhs => rw [show 2*(r+1)-1=2*r+1 by omega,show 2*(r+1)=(2*r+1)+1 by omega,Nat.factorial_succ]
  push_cast
  have hF:(Nat.factorial (2*r+1):ℚ)≠0 := by positivity
  have hr:((r:ℚ)+1)≠0 := by positivity
  field_simp [hF,hr,show (2*(r:ℚ)+1+1)≠0 by positivity]
  ring

lemma SCh_odd (r:ℕ) : coeff ℚ (2*r+1) (S*Ch)=0 := by
  have h:=congrArg (coeff ℚ (2*(r+1))) X_SCh
  rw [mul_assoc,show (X:F)=X^1 by simp,show 2*(r+1)=2*r+1+1 by omega,coeff_X_pow_mul,coeff_C_mul,map_sub,coeff_E,coeff_E,
      show 2*r+1+1=2*(r+1) by omega,neg_pow,show (-1:ℚ)^(2*(r+1))=1 by rw [pow_mul];norm_num] at h
  rw [h]
  ring

/-- Convolution with an even formal series. -/
theorem even_conv (A B:F) (p:ℕ) (hB:∀ r, coeff ℚ (2*r+1) B=0) :
    coeff ℚ (2*p) (B*A)=∑ r∈range (p+1),coeff ℚ (2*r) B*coeff ℚ (2*(p-r)) A := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ k∈range (2*p+1),coeff ℚ k B*coeff ℚ (2*p-k) A)=_
  let f : ℕ→ℕ := fun k=>2*k
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hsub : (range (p+1)).image f ⊆ range (2*p+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (by dsimp [f]; have := mem_range.mp hk; omega)
  rw [←sum_subset hsub]
  · rw [sum_image (fun _ _ _ _ he=>hf he)]
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    rw [show 2*p-2*k=2*(p-k) by omega]
  · intro j hj hn
    have hodd:j%2≠0 := by
      intro hh
      apply hn
      refine mem_image.mpr ⟨j/2,mem_range.mpr ?_,?_⟩
      · have := mem_range.mp hj; omega
      · dsimp [f]; omega
    rw [show coeff ℚ j B=0 by
      conv_lhs => rw [show j=2*(j/2)+1 by omega]
      exact hB _,zero_mul]

lemma coeff_X_der (A:F) (n:ℕ) :
    coeff ℚ n ((X:F)*der A)=(n:ℚ)*coeff ℚ n A := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [show (X:F)=X^1 by simp,coeff_X_pow_mul,coeff_derivativeFun]
    push_cast
    ring

lemma coeff_X2_der2 (A:F) (n:ℕ) :
    coeff ℚ n ((X:F)^2*der (der A))=(n:ℚ)*((n:ℚ)-1)*coeff ℚ n A := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero => simp [coeff_X_pow_mul']
    | succ n =>
      rw [show n+1+1=n+2 by omega,coeff_X_pow_mul,coeff_derivativeFun,coeff_derivativeFun]
      push_cast
      ring

#print axioms even_conv
#print axioms S2_even
#print axioms SCh_even
end
end VenezianoEndpoints.PS
