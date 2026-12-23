import ConnGlobal

open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- Standard coefficient of the unnormalized C_l^nu in x^(l+2k). -/
def monA (D l k : ℕ) : ℝ :=
  (Nat.factorial (l+2*k):ℝ)*((l:ℝ)+nu D) /
    (2^(l+2*k)*(Nat.factorial k:ℝ)*rising (nu D) (l+k+1))

def monAt (D n l : ℕ) : ℝ :=
  if l≤n ∧ l%2=n%2 then monA D l ((n-l)/2) else 0

theorem monA_pos (D l k : ℕ) (hD : 4≤D) : 0<monA D l k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hν : 0<nu D := by unfold nu; linarith
  unfold monA
  exact div_pos (mul_pos (by positivity) (by positivity))
    (mul_pos (mul_pos (by positivity) (by positivity)) (rising_pos _ hν _))

lemma monA_prev_l (D l k : ℕ) (hD : 4≤D) (hl : 1≤l) :
    monA D (l-1) k =
      (2*((l:ℝ)-1+nu D)*(nu D+(l:ℝ)+(k:ℝ)))/
        (((l:ℝ)+2*(k:ℝ))*((l:ℝ)+nu D))*monA D l k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hν : 0<nu D := by unfold nu; linarith
  have hlr : (1:ℝ)≤l := by exact_mod_cast hl
  have hR : rising (nu D) (l+k)≠0 := ne_of_gt (rising_pos _ hν _)
  have hF : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he1 : l+2*k=(l-1+2*k)+1 := by omega
  have he2 : l+k=(l-1+k)+1 := by omega
  unfold monA
  rw [he1,Nat.factorial_succ,pow_succ,rising_end (nu D) (l+k)]
  rw [show l-1+k+1=l+k by omega]
  push_cast [Nat.cast_sub hl]
  have hd : (l:ℝ)+2*(k:ℝ)≠0 := by linarith [show (0:ℝ)≤k by positivity]
  have hd2 : (l:ℝ)+nu D≠0 := by positivity
  have hd3 : nu D+(l:ℝ)+(k:ℝ)≠0 := by positivity
  field_simp [hF,hR,hd,hd2,hd3]
  ring

lemma monA_prev_diag (D l k : ℕ) (hD : 4≤D) (hk : 1≤k) :
    monA D (l+1) (k-1) =
      (2*(k:ℝ)*((l:ℝ)+1+nu D))/
        (((l:ℝ)+2*(k:ℝ))*((l:ℝ)+nu D))*monA D l k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hν : 0<nu D := by unfold nu; linarith
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hR : rising (nu D) (l+k+1)≠0 := ne_of_gt (rising_pos _ hν _)
  have hF : (Nat.factorial (k-1):ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he1 : l+2*k=(l+1+2*(k-1))+1 := by omega
  unfold monA
  rw [he1,Nat.factorial_succ,pow_succ,show l+1+(k-1)+1=l+k+1 by omega]
  conv_rhs => rw [show k=(k-1)+1 by omega,Nat.factorial_succ]
  push_cast [Nat.cast_sub hk]
  have hd : (l:ℝ)+2*(k:ℝ)≠0 := by linarith [show (0:ℝ)≤l by positivity]
  have hd2 : (l:ℝ)+nu D≠0 := by positivity
  have hd3 : (k:ℝ)≠0 := by linarith
  field_simp [hF,hR,hd,hd2,hd3]
  ring

theorem monA_rec (D l k : ℕ) (hD : 4≤D) (hn : 0<l+2*k) :
    monA D l k =
      (if l=0 then 0 else liftU D (l-1)*monA D (l-1) k) +
        (if k=0 then 0 else downU D (l+1)*monA D (l+1) (k-1)) := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hν : 0<nu D := by unfold nu; linarith
  by_cases hl0:l=0
  · subst l
    have hk : 1≤k := by omega
    have hkr : (1:ℝ)≤k := by exact_mod_cast hk
    simp only [if_pos rfl,if_neg (show k≠0 by omega),zero_add]
    rw [monA_prev_diag D 0 k hD hk]
    unfold downU
    norm_num
    have e : (D:ℝ)-3=2*nu D := by unfold nu; ring
    rw [show 1+(D:ℝ)-4=2*nu D by unfold nu; ring,
      show 2+(D:ℝ)-3=2*(1+nu D) by unfold nu; ring]
    have hk1 : (k:ℝ)≠0 := by linarith
    have hν1 : 1+nu D≠0 := by positivity
    field_simp [ne_of_gt hν,hk1,hν1]
    ring
  · have hl : 1≤l := by omega
    have hlr : (1:ℝ)≤l := by exact_mod_cast hl
    by_cases hk0:k=0
    · subst k
      simp only [if_neg hl0,if_pos rfl,add_zero]
      rw [monA_prev_l D l 0 hD hl]
      unfold liftU
      push_cast [Nat.cast_sub hl]
      have e : (D:ℝ)-3=2*nu D := by unfold nu; ring
      rw [show 2*((l:ℝ)-1)+(D:ℝ)-3=2*((l:ℝ)-1+nu D) by unfold nu; ring]
      norm_num
      have hh1 : (l:ℝ)≠0 := by linarith
      have hh2 : (l:ℝ)+nu D≠0 := by positivity
      have hh3 : (l:ℝ)-1+nu D≠0 := by linarith
      field_simp [hh1,hh2,hh3]
      ring
    · have hk : 1≤k := by omega
      have hkr : (1:ℝ)≤k := by exact_mod_cast hk
      simp only [if_neg hl0,if_neg hk0]
      rw [monA_prev_l D l k hD hl,monA_prev_diag D l k hD hk]
      unfold liftU downU
      simp only [if_neg (Nat.succ_ne_zero l)]
      push_cast [Nat.cast_sub hl]
      have e : (D:ℝ)-3=2*nu D := by unfold nu; ring
      rw [show 2*((l:ℝ)-1)+(D:ℝ)-3=2*((l:ℝ)-1+nu D) by unfold nu; ring,
        show 2*((l:ℝ)+1)+(D:ℝ)-3=2*((l:ℝ)+1+nu D) by unfold nu; ring,
        show (l:ℝ)+1+(D:ℝ)-4=(l:ℝ)+2*nu D by unfold nu; ring]
      have hh1 : (l:ℝ)+2*(k:ℝ)≠0 := by positivity
      have hh2 : (l:ℝ)+nu D≠0 := by positivity
      have hh3 : (l:ℝ)-1+nu D≠0 := by linarith
      have hh4 : (l:ℝ)+1+nu D≠0 := by positivity
      field_simp [hh1,hh2,hh3,hh4]
      ring

#print axioms monA_rec
end
end VenezianoEndpoints
