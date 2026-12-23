import RecurrenceAlgebra
import Mathlib.Data.Real.Sqrt

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def vCoeff (r : ℕ) : ℝ := (2:ℝ)^(2*r-1)/(Nat.factorial (2*r):ℝ)
def recC (L ell p r : ℕ) : ℝ :=
    vCoeff r*recurrenceD L ell p r/recurrenceDen ell p

theorem v_pos (r : ℕ) : 0<vCoeff r := by unfold vCoeff; positivity

theorem v_succ (r : ℕ) (hr : 1≤r) :
    vCoeff (r+1) = 4*vCoeff r/((2*(r:ℝ)+2)*(2*(r:ℝ)+1)) := by
  unfold vCoeff
  rw [show 2*(r+1)-1=2*r-1+2 by omega,pow_add,
      show 2*(r+1)=2*r+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have h1 : 0<(2*(r:ℝ)+1) := by positivity
  have h2 : 0<(2*(r:ℝ)+2) := by positivity
  have hf : (Nat.factorial (2*r):ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [ne_of_gt h1,ne_of_gt h2,hf]
  ring

lemma den_pos (l p : ℕ) (hp : 1≤p) : 0<recurrenceDen l p := by
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  unfold recurrenceDen
  positivity

theorem recC_pre_pos (L l p r : ℕ) (hL : 2≤L)
    (hr : 2≤r) (hrp : r≤p+1) (hp : p≤L-1) : 0<recC L l p r := by
  unfold recC
  apply div_pos (mul_pos (v_pos r) _) (den_pos l p (by omega))
  apply recurrence_pre_last_positive
  · exact_mod_cast hL
  · positivity
  · exact_mod_cast hr
  · exact_mod_cast hrp
  · have h : (p:ℝ)≤((L-1:ℕ):ℝ) := by exact_mod_cast hp
    push_cast [Nat.cast_sub (by omega : 1≤L)] at h
    exact h

theorem recC_last_pos (L l r : ℕ) (hr : 3≤r) (hrL : r≤L+1) : 0<recC L l L r := by
  unfold recC
  exact div_pos (mul_pos (v_pos r) (last_row_positive L l r (by positivity)
    (by exact_mod_cast hr) (by exact_mod_cast hrL))) (den_pos l L (by omega))

theorem recC_cauchy (L l R : ℕ) (hR : 3≤R) (hRL : R≤L) :
    recC L l (L-1) R < (3/2)*Real.sqrt (recC L l L (R+1)*recC L l (L-2) (R-1)) := by
  have hL : 3≤L := by omega
  have hM := recC_pre_pos L l (L-1) R (by omega) (by omega) (by omega) (by omega)
  have hP := recC_last_pos L l (R+1) (by omega) (by omega)
  have hQ := recC_pre_pos L l (L-2) (R-1) (by omega) (by omega) (by omega) (by omega)
  have hRr : (3:ℝ)≤R := by exact_mod_cast hR
  have hraw := cauchy_ratio_cleared (L:ℝ) (l:ℝ) (R:ℝ) (by positivity) hRr (by exact_mod_cast hRL)
  let a:ℝ:=(2*(R:ℝ)+2)*(2*(R:ℝ)+1)
  let b:ℝ:=(2*(R:ℝ))*(2*(R:ℝ)-1)
  have ha : 0<a := by dsimp[a]; positivity
  have hb : 0<b := by dsimp[b]; apply mul_pos <;> linarith
  have hvp : vCoeff (R+1)=4*vCoeff R/a := v_succ R (by omega)
  have hvq : vCoeff R=4*vCoeff (R-1)/b := by
    have h:=v_succ (R-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤R)] at h
    push_cast [Nat.cast_sub (by omega : 1≤R)] at h
    convert h using 1 <;> dsimp [b] <;> ring
  have hv : (vCoeff R)^2*b = vCoeff (R+1)*vCoeff (R-1)*a := by
    rw [hvp,(show vCoeff (R-1)=vCoeff R*b/4 by
      have h: vCoeff R*b=4*vCoeff (R-1):=(eq_div_iff (ne_of_gt hb)).mp hvq
      linarith)]
    field_simp [ne_of_gt ha]
    ring
  have hmul := mul_lt_mul_of_pos_right hraw (mul_pos (v_pos (R+1)) (v_pos (R-1)))
  have hA : (4*a*(recurrenceD (L:ℝ) (l:ℝ) ((L:ℝ)-1) R)^2*recurrenceDen l L*recurrenceDen l ((L:ℝ)-2))*
      (vCoeff (R+1)*vCoeff (R-1)) =
      b*(4*(vCoeff R)^2*(recurrenceD (L:ℝ) (l:ℝ) ((L:ℝ)-1) R)^2*recurrenceDen l L*recurrenceDen l ((L:ℝ)-2)) := by
    linear_combination (4*(recurrenceD (L:ℝ) (l:ℝ) ((L:ℝ)-1) R)^2*recurrenceDen l L*recurrenceDen l ((L:ℝ)-2))*(-hv)
  have hB : (9*b*recurrenceD (L:ℝ) l L ((R:ℝ)+1)*recurrenceD L l ((L:ℝ)-2) ((R:ℝ)-1)*(recurrenceDen l ((L:ℝ)-1))^2)*
      (vCoeff (R+1)*vCoeff (R-1)) =
      b*(9*vCoeff (R+1)*vCoeff (R-1)*recurrenceD (L:ℝ) l L ((R:ℝ)+1)*recurrenceD L l ((L:ℝ)-2) ((R:ℝ)-1)*(recurrenceDen l ((L:ℝ)-1))^2) := by ring
  change _ < _ at hmul
  rw [show 4*(2*(R:ℝ)+2)*(2*(R:ℝ)+1)=4*a by dsimp[a];ring,
      show 9*(2*(R:ℝ))*(2*(R:ℝ)-1)=9*b by dsimp[b];ring,hA,hB] at hmul
  have hc := (mul_lt_mul_left hb).mp hmul
  have hsq : (recC L l (L-1) R)^2 < (9/4)*(recC L l L (R+1)*recC L l (L-2) (R-1)) := by
    unfold recC
    push_cast [Nat.cast_sub (by omega : 1≤L),Nat.cast_sub (by omega : 2≤L),Nat.cast_sub (by omega : 1≤R)]
    have hd1 : 0<recurrenceDen l ((L:ℝ)-1) := by simpa [Nat.cast_sub (by omega : 1≤L)] using den_pos l (L-1) (by omega)
    have hd2 : 0<recurrenceDen l L := den_pos l L (by omega)
    have hd3 : 0<recurrenceDen l ((L:ℝ)-2) := by simpa [Nat.cast_sub (by omega : 2≤L)] using den_pos l (L-2) (by omega)
    rw [div_pow,div_mul_div_comm,mul_div_assoc]
    repeat' rw [←mul_div_assoc]
    apply (div_lt_div_iff₀ (sq_pos_of_pos hd1) (mul_pos hd2 hd3)).2
    nlinarith
  have hprod : 0<recC L l L (R+1)*recC L l (L-2) (R-1) := mul_pos hP hQ
  have hs := Real.sq_sqrt hprod.le
  nlinarith [Real.sqrt_nonneg (recC L l L (R+1)*recC L l (L-2) (R-1))]
  
theorem recC_tail (L l R : ℕ) (hR : 3≤R) (hRL : R≤L) :
    vCoeff R ≤ ((l:ℝ)+2*(L:ℝ)+1)*recC L l L (R+1) := by
  let N:ℝ:=(l:ℝ)+2*(L:ℝ)+1
  let a:ℝ:=(2*(R:ℝ)+2)*(2*(R:ℝ)+1)
  have hRr : (3:ℝ)≤R := by exact_mod_cast hR
  have hLR : (R:ℝ)≤L := by exact_mod_cast hRL
  have hN : 7≤N := by dsimp[N]; linarith [show (0:ℝ)≤l by positivity]
  have hN0 : 0<N := by linarith
  have ha : 0<a := by dsimp[a]; positivity
  have hd : 0<recurrenceDen l L := den_pos l L (by omega)
  have hden : recurrenceDen l L ≤ N*(N+5) := by
    dsimp [N,recurrenceDen]
    nlinarith [show (0:ℝ)≤l by positivity]
  have hD : 2*N*(R:ℝ)*((R:ℝ)+1) ≤ recurrenceD L l L ((R:ℝ)+1) :=
    recurrenceD_tail_lower L l R (by positivity) hRr hLR
  have hcoef : 4*N*(R:ℝ) ≥ (2*(R:ℝ)+1)*(N+5) := by
    nlinarith [mul_nonneg (show 0≤N-7 by linarith) (show 0≤2*(R:ℝ)-1 by linarith)]
  have hcross : a*recurrenceDen l L ≤ 4*N*recurrenceD L l L ((R:ℝ)+1) := by
    calc
      _ ≤ a*(N*(N+5)) := mul_le_mul_of_nonneg_left hden ha.le
      _ ≤ 4*N*(2*N*(R:ℝ)*((R:ℝ)+1)) := by
        dsimp[a]
        nlinarith [mul_le_mul_of_nonneg_left hcoef (show 0≤2*((R:ℝ)+1)*N by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hrat : 1 ≤ 4*N*recurrenceD L l L ((R:ℝ)+1)/(a*recurrenceDen l L) := by
    apply (le_div_iff₀ (mul_pos ha hd)).2
    simpa using hcross
  calc
    vCoeff R ≤ vCoeff R*(4*N*recurrenceD L l L ((R:ℝ)+1)/(a*recurrenceDen l L)) := by
      simpa using mul_le_mul_of_nonneg_left hrat (v_pos R).le
    _ = _ := by
      unfold recC
      rw [v_succ R (by omega)]
      push_cast
      change vCoeff R*(4*N*recurrenceD L l L ((R:ℝ)+1)/(a*recurrenceDen l L))=
        N*(4*vCoeff R/a*recurrenceD L l L ((R:ℝ)+1)/recurrenceDen l L)
      field_simp [ne_of_gt ha,ne_of_gt hd]
      ring

theorem exact_C1_C2_C3 (L l : ℕ) (hL : 3≤L) :
    recC L l L 2=C1 L l ∧ recC L l (L-1) 2=C2 L l ∧
    recC L l L 3+recC L l L 2*recC L l (L-1) 2=C3 L l := by
  have hLr : (3:ℝ)≤L := by exact_mod_cast hL
  have hl : (0:ℝ)≤l := by positivity
  have h0 : (L:ℝ)≠0 := by linarith
  have h1 : (L:ℝ)-1≠0 := by linarith
  have h2 : 2*(L:ℝ)+2*(l:ℝ)+7≠0 := by linarith
  have h3 : 2*(L:ℝ)+2*(l:ℝ)+5≠0 := by linarith
  have d1 : recurrenceD L l L 2 = (l:ℝ)^2+3*(l:ℝ)-8*(L:ℝ)+8 := by unfold recurrenceD; dsimp only; ring
  have d2 : recurrenceD L l ((L-1:ℕ):ℝ) 2 = (l:ℝ)^2+11*(l:ℝ)+8*(L:ℝ)+14 := by
    unfold recurrenceD
    push_cast [Nat.cast_sub (by omega : 1≤L)]
    ring
  have d3 : recurrenceD L l L 3 = (l:ℝ)^2+13*(l:ℝ)+12*(L:ℝ)+16 := by unfold recurrenceD; dsimp only; ring
  have den1 : recurrenceDen l L = 2*(L:ℝ)*(2*(L:ℝ)+2*(l:ℝ)+7) := by unfold recurrenceDen; ring
  have den2 : recurrenceDen l ((L-1:ℕ):ℝ) = 2*((L:ℝ)-1)*(2*(L:ℝ)+2*(l:ℝ)+5) := by
    unfold recurrenceDen
    push_cast [Nat.cast_sub (by omega : 1≤L)]
    ring
  have e1 : recC L l L 2=C1 L l := by
    unfold recC C1
    norm_num only [Nat.cast_ofNat]
    rw [d1,den1]
    norm_num [vCoeff,Nat.factorial]
    field_simp [h0,h2]
    <;> ring <;> simp
  have e2 : recC L l (L-1) 2=C2 L l := by
    unfold recC C2
    norm_num only [Nat.cast_ofNat]
    rw [d2,den2]
    norm_num [vCoeff,Nat.factorial]
    field_simp [h1,h3]
    <;> ring <;> simp
  have e3 : recC L l L 3 = ((l:ℝ)^2+13*(l:ℝ)+12*(L:ℝ)+16)/(45*(L:ℝ)*(2*(L:ℝ)+2*(l:ℝ)+7)) := by
    unfold recC
    norm_num only [Nat.cast_ofNat]
    rw [d3,den1]
    norm_num [vCoeff,Nat.factorial]
    field_simp [h0,h2]
    <;> ring <;> simp
  exact ⟨e1,e2,by rw [e1,e2,e3]; rfl⟩

#print axioms recC_cauchy
#print axioms recC_tail
#print axioms exact_C1_C2_C3
end
end VenezianoEndpoints
