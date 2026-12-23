import PowerSeriesProjection
open scoped PowerSeries BigOperators
open Finset PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def qRise (a:ℚ) (k:ℕ) : ℚ := ∏ j∈range k,(a+(j:ℚ))
lemma qRise_pos (a:ℚ) (ha:0<a) (k:ℕ) : 0<qRise a k := by
  unfold qRise
  apply prod_pos
  intro j _
  positivity
lemma qRise_succ (a:ℚ) (k:ℕ) : qRise a (k+1)=qRise a k*(a+k) := by
  simp only [qRise,prod_range_succ]

def phiQ (N l k:ℕ) : ℚ := ((N:ℚ)^2/4)^k/((Nat.factorial k:ℚ)*qRise ((l:ℚ)+9/2) k)

lemma phiQ_cast (N l k:ℕ) : (phiQ N l k:ℝ)=phiCoeff N l k := by
  unfold phiQ phiCoeff qRise rising
  push_cast
  norm_num [nu]
  ring_nf

lemma phiQ_succ (N l k:ℕ):
    phiQ N l (k+1)*((2:ℚ)*(k+1))*(2*(k:ℚ)+2*(l:ℚ)+9)=(N:ℚ)^2*phiQ N l k := by
  unfold phiQ
  rw [pow_succ,Nat.factorial_succ,qRise_succ]
  push_cast
  have hR := ne_of_gt (qRise_pos ((l:ℚ)+9/2) (by positivity) k)
  have hk : (Nat.factorial k:ℚ)≠0 := by positivity
  have hk' : (k:ℚ)+1≠0 := by positivity
  have hz : (l:ℚ)+9/2+k≠0 := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_div_assoc]
  conv_rhs => rw [←mul_div_assoc]
  apply (div_eq_div_iff (by exact mul_ne_zero (mul_ne_zero hk' hk) (mul_ne_zero hR hz))
    (mul_ne_zero hk hR)).mpr
  ring

def Phi (N l:ℕ) : F := PowerSeries.mk (fun n=>if n%2=0 then phiQ N l (n/2) else 0)

lemma Phi_even (N l k:ℕ) : coeff ℚ (2*k) (Phi N l)=phiQ N l k := by
  rw [Phi,coeff_mk,if_pos (by omega),show 2*k/2=k by omega]

lemma Phi_odd (N l k:ℕ) : coeff ℚ (2*k+1) (Phi N l)=0 := by
  rw [Phi,coeff_mk,if_neg (by omega)]

lemma Phi_const (N l:ℕ) : constantCoeff ℚ (Phi N l)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,show 0=2*0 by rfl,Phi_even]
  simp [phiQ,qRise]

/-- The exact formal modified-Bessel equation used in WWZ Appendix A.1. -/
theorem phi_ode (N l:ℕ) :
    (X:F)*der (der (Phi N l))+C ℚ (2*(l:ℚ)+8)*der (Phi N l)
      -C ℚ ((N:ℚ)^2)*X*Phi N l=0 := by
  ext n
  cases n with
  | zero =>
    simp only [map_sub,map_add,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,
      zero_mul,constantCoeff_C,zero_add,mul_zero,map_zero,sub_zero]
    rw [←coeff_zero_eq_constantCoeff_apply]
    change (2*(l:ℚ)+8)*coeff ℚ 0 (der (Phi N l))=0
    rw [coeff_derivativeFun,show 0+1=2*0+1 by rfl,Phi_odd]
    ring
  | succ n =>
    have hx (p:F) : coeff ℚ (n+1) (X*p)=coeff ℚ n p := by
      rw [show (X:F)=X^1 by simp,coeff_X_pow_mul]
    have hc : coeff ℚ (n+1) (C ℚ ((N:ℚ)^2)*X*Phi N l)=
        (N:ℚ)^2*coeff ℚ n (Phi N l) := by rw [mul_assoc,coeff_C_mul,hx]
    rw [map_sub, map_add,hx,coeff_C_mul,hc,map_zero]
    change coeff ℚ n (der (der (Phi N l)))+(2*(l:ℚ)+8)*coeff ℚ (n+1) (der (Phi N l))-
         (N:ℚ)^2*coeff ℚ n (Phi N l)=0
    simp only [coeff_derivativeFun]
    by_cases he:n%2=0
    · let k:=n/2
      have hn:n=2*k := by dsimp [k]; omega
      have hn2:n+1+1=2*(k+1) := by omega
      rw [hn2,hn,Phi_even,Phi_even]
      have h:=phiQ_succ N l k
      push_cast at *
      nlinarith
    · let k:=n/2
      have hn:n=2*k+1 := by dsimp [k]; omega
      have hn2:n+1+1=2*(k+1)+1 := by omega
      rw [hn2,hn,Phi_odd,Phi_odd]
      ring

#print axioms phi_ode
end
end VenezianoEndpoints.PS
