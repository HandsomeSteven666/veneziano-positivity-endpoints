import BesselODE
import SinhCoefficients
open scoped PowerSeries BigOperators
open Finset PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def hQ (N l p:ℕ) : ℚ := coeff ℚ (2*p) (H N l)

def rawC (N l p r:ℕ) : ℚ :=
  let q:=2*((p-r:ℕ):ℚ)
  let a:=2*(l:ℚ)+8
  q*(q-1+2*(N:ℚ)*(r:ℚ)+a)-
    (N:ℚ)*((2*(N:ℚ)-a)*(r:ℚ)+(N:ℚ)-1)

theorem coefficient_ode (N l p:ℕ) (hN:2≤N) :
    ∑ r∈range (p+1),vQ (r+1)*rawC N l p r*hQ N l (p-r) =
      (N:ℚ)*(1-(N:ℚ))*hQ N l p := by
  let A:=H N l
  have he := H_ode N l hN
  have he' : S^2*(X^2*der (der A))+C ℚ (2*(N:ℚ))*(S*Ch*(X*der A))+
      C ℚ (2*(l:ℚ)+8-2*(N:ℚ))*(S^2*(X*der A)) =
        C ℚ ((N:ℚ)*(1-(N:ℚ)))*A+
        C ℚ ((N:ℚ)*(2*(N:ℚ)-2*(l:ℚ)-8))*(S*Ch*A)+
        C ℚ ((N:ℚ)*(2*(l:ℚ)+8-(N:ℚ)-1))*(S^2*A) := by
    simp only [map_mul] at *
    linear_combination he
  have hc := congrArg (coeff ℚ (2*p)) he'
  rw [map_add,map_add,map_add,map_add] at hc
  simp only [coeff_C_mul] at hc
  rw [even_conv _ _ p S2_odd,even_conv _ _ p SCh_odd,even_conv _ _ p S2_odd,
      even_conv _ _ p SCh_odd,even_conv _ _ p S2_odd] at hc
  simp only [S2_even,SCh_even,coeff_X_der,coeff_X2_der2] at hc
  simp_rw [show ∀ k:ℕ, coeff ℚ (2*k) A=hQ N l k from fun _=>rfl] at hc
  push_cast at hc
  simp_rw [mul_sum] at hc
  -- Put the scalar multiple of each convolution under one finite sum.
  have hh : (∑ r∈range (p+1),vQ (r+1)*rawC N l p r*hQ N l (p-r)) =
    (∑ r∈range (p+1),vQ (r+1)*(2*((p-r:ℕ):ℚ))*((2*((p-r:ℕ):ℚ))-1)*hQ N l (p-r))+
    (∑ r∈range (p+1),2*(N:ℚ)*(((r:ℚ)+1)*vQ (r+1)*(2*((p-r:ℕ):ℚ))*hQ N l (p-r)))+
    (∑ r∈range (p+1),(2*(l:ℚ)+8-2*(N:ℚ))*(vQ (r+1)*(2*((p-r:ℕ):ℚ))*hQ N l (p-r)))-
    (∑ r∈range (p+1),(N:ℚ)*(2*(N:ℚ)-2*(l:ℚ)-8)*(((r:ℚ)+1)*vQ (r+1)*hQ N l (p-r)))-
    (∑ r∈range (p+1),(N:ℚ)*(2*(l:ℚ)+8-(N:ℚ)-1)*(vQ (r+1)*hQ N l (p-r))) := by
    simp only [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    unfold rawC
    dsimp only
    ring
  rw [hh]
  -- Normalize each summand before using the original coefficient equation.
  have h1 : (∑ r∈range (p+1),vQ (r+1)*(2*((p-r:ℕ):ℚ))*((2*((p-r:ℕ):ℚ))-1)*hQ N l (p-r)) =
      ∑ r∈range (p+1),vQ (r+1)*(2*((p-r:ℕ):ℚ)*(2*((p-r:ℕ):ℚ)-1)*hQ N l (p-r)) := by
    apply sum_congr rfl;intro r hr;ring
  have h2 : (∑ r∈range (p+1),2*(N:ℚ)*(((r:ℚ)+1)*vQ (r+1)*(2*((p-r:ℕ):ℚ))*hQ N l (p-r))) =
      ∑ r∈range (p+1),2*(N:ℚ)*(((r:ℚ)+1)*vQ (r+1)*(2*((p-r:ℕ):ℚ)*hQ N l (p-r))) := by
    apply sum_congr rfl;intro r hr;ring
  have h3 : (∑ r∈range (p+1),(2*(l:ℚ)+8-2*(N:ℚ))*(vQ (r+1)*(2*((p-r:ℕ):ℚ))*hQ N l (p-r))) =
      ∑ r∈range (p+1),(2*(l:ℚ)+8-2*(N:ℚ))*(vQ (r+1)*(2*((p-r:ℕ):ℚ)*hQ N l (p-r))) := by
    apply sum_congr rfl;intro r hr;ring
  rw [h1,h2,h3]
  linarith

theorem h_recurrence (N l L:ℕ) (hN:2≤N) (hNL:N=l+2*L+1) :
    recurrenceHyp L l (hSeq N l) := by
  refine ⟨hSeq_zero N l,?_⟩
  intro p hp hpL
  have he:=coefficient_ode N l p hN
  rw [sum_range_succ'] at he
  have hzero : vQ (0+1)*rawC N l p 0*hQ N l (p-0)=
    (4*(p:ℚ)*((p:ℚ)+(l:ℚ)+7/2)-(N:ℚ)*((N:ℚ)-1))*hQ N l p := by
    unfold rawC vQ
    norm_num <;> ring <;> simp
  rw [hzero] at he
  have he' : (4*(p:ℚ)*((p:ℚ)+(l:ℚ)+7/2))*hQ N l p =
    ∑ j∈range p,-(vQ (j+1+1)*rawC N l p (j+1)*hQ N l (p-(j+1))) := by
    rw [sum_neg_distrib]
    linarith
  have hc := congrArg (fun x:ℚ=>(x:ℝ)) he'
  push_cast at hc
  have hD : 0<recurrenceDen l p := den_pos l p hp
  have heq : recurrenceDen l p*hSeq N l p =
    ∑ j∈range p, vCoeff (j+2)*recurrenceD L l p (j+2)*hSeq N l (p-1-j) := by
    calc
      _ = ∑ j∈range p, -(↑(vQ (j+1+1)):ℝ)*(↑(rawC N l p (j+1)):ℝ)*(↑(hQ N l (p-(j+1))):ℝ) := by
        simpa [recurrenceDen,hSeq,hQ,neg_mul] using hc
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [show j+1+1=j+2 by omega,vQ_cast,show p-(j+1)=p-1-j by omega]
        have hraw : (rawC N l p (j+1):ℝ)= -recurrenceD L l p (j+2) := by
          have hj' := mem_range.mp hj
          unfold rawC recurrenceD
          dsimp only
          push_cast [Nat.cast_sub (by omega : j+1≤p)]
          rw [hNL]
          push_cast
          ring
        rw [hraw]
        change _ = _ * _ * (hQ N l (p-1-j):ℝ)
        ring
  unfold recC
  calc
    _ = (∑ j∈range p,vCoeff (j+2)*recurrenceD L l p (j+2)*hSeq N l (p-1-j))/recurrenceDen l p :=
      (eq_div_iff (ne_of_gt hD)).mpr (by rw [mul_comm];exact heq)
    _ = _ := by
      rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro j hj
      push_cast
      ring

#print axioms h_recurrence
end
end VenezianoEndpoints.PS
