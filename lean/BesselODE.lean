import SinhSeries
open scoped PowerSeries
open PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

lemma der_pow_succ (P:F) (m:ℕ) : der (P^(m+1))=C ℚ ((m+1:ℕ):ℚ)*P^m*der P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ P (m+1),der_mul,ih]
    push_cast
    simp only [map_add,map_one,map_ofNat]
    rw [pow_succ P m]
    ring

lemma der2_phi (m l:ℕ) :
    der (der (Phi (m+2) l)) =
     C ℚ ((m+2:ℕ):ℚ)*C ℚ ((m+1:ℕ):ℚ)*S^m*(der S)^2*H (m+2) l+
     C ℚ ((m+2:ℕ):ℚ)*S^(m+1)*der (der S)*H (m+2) l+
     2*C ℚ ((m+2:ℕ):ℚ)*S^(m+1)*der S*der (H (m+2) l)+
     S^(m+2)*der (der (H (m+2) l)) := by
  conv_lhs => rw [phi_H]
  rw [der_mul,der_pow_succ S (m+1)]
  simp only [der_add,der_mul,der_C,der_pow_succ,mul_zero,zero_mul,add_zero]
  ring

/-- Formal WWZ Appendix A.1 differential equation, without analytic hypotheses. -/
theorem H_ode (N l:ℕ) (hN:2≤N) :
    (X:F)^2*S^2*der (der (H N l))+
      (C ℚ (2*(N:ℚ))*X*S*Ch+C ℚ (2*(l:ℚ)+8-2*(N:ℚ))*X*S^2)*der (H N l)
    = C ℚ (N:ℚ)*(C ℚ (1-(N:ℚ))+C ℚ (2*(N:ℚ)-2*(l:ℚ)-8)*S*Ch+
      C ℚ (2*(l:ℚ)+8-(N:ℚ)-1)*S^2)*H N l := by
  obtain ⟨m,hm⟩ : ∃ m:ℕ,N=m+2 := ⟨N-2,by omega⟩
  subst N
  let h:=H (m+2) l
  let n:F:=C ℚ (((m+2:ℕ):ℚ))
  let a:F:=C ℚ (2*(l:ℚ)+8)
  have e1:der (Phi (m+2) l)=S^(m+2)*der h+n*S^(m+1)*der S*h := by
    rw [phi_H,der_mul,der_pow_succ S (m+1)]
    simp [n,h]
    ring
  have e2:der (der (Phi (m+2) l))=
    n*(n-1)*S^m*(der S)^2*h+n*S^(m+1)*der (der S)*h+
      2*n*S^(m+1)*der S*der h+S^(m+2)*der (der h) := by
    rw [der2_phi]
    have hn : C ℚ (((m+1:ℕ):ℚ))=n-1 := by dsimp[n];push_cast;simp only [map_add,map_one,map_ofNat];ring
    rw [hn]
  have he := phi_ode (m+2) l
  rw [e2,e1,phi_H,show C ℚ (((m+2:ℕ):ℚ)^2)=n^2 by rw [map_pow]] at he
  change X*(n*(n-1)*S^m*(der S)^2*h+n*S^(m+1)*der (der S)*h+2*n*S^(m+1)*der S*der h+
    S^(m+2)*der (der h))+a*(S^(m+2)*der h+n*S^(m+1)*der S*h)-n^2*X*(S^(m+2)*h)=0 at he
  let z:F := X^2*S^2*der (der h)+(2*n*X*S*(X*der S)+a*X*S^2)*der h+
    (n*(n-1)*(X*der S)^2+n*S*(X^2*der (der S))+a*n*S*(X*der S)-n^2*X^2*S^2)*h
  have hz : S^m*z=0 := by
    calc
      _ = X*(X*(n*(n-1)*S^m*(der S)^2*h+n*S^(m+1)*der (der S)*h+
          2*n*S^(m+1)*der S*der h+S^(m+2)*der (der h))+
          a*(S^(m+2)*der h+n*S^(m+1)*der S*h)-n^2*X*(S^(m+2)*h)) := by
        dsimp [z]; rw [pow_succ S (m+1),pow_succ S m]; ring
      _ = 0 := by rw [he,mul_zero]
  have hS:S≠0 := by intro hc; have hh:=S_const; rw [hc,map_zero] at hh; norm_num at hh
  have hz0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hS)
  dsimp [z] at hz0
  rw [X_S_der,X2_S_der2] at hz0
  have hs : Ch^2-X^2*S^2=1 := Ch_square
  have heq : X^2*S^2*der (der h)+(2*n*X*S*Ch+(a-2*n)*X*S^2)*der h =
      n*((1-n)+(2*n-a)*S*Ch+(a-n-1)*S^2)*h := by
    linear_combination hz0 - n*(n-1)*h*(hs)
  change X^2*S^2*der (der h)+(C ℚ (2*((m+2:ℕ):ℚ))*X*S*Ch+
    C ℚ (2*(l:ℚ)+8-2*((m+2:ℕ):ℚ))*X*S^2)*der h =
    n*(C ℚ (1-((m+2:ℕ):ℚ))+C ℚ (2*((m+2:ℕ):ℚ)-2*(l:ℚ)-8)*S*Ch+
    C ℚ (2*(l:ℚ)+8-((m+2:ℕ):ℚ)-1)*S^2)*h
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat]
  dsimp [n,a] at heq
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat] at heq
  linear_combination heq

#print axioms H_ode
end
end VenezianoEndpoints.PS
