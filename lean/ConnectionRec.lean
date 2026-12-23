import Connection

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def connB (D l k : ℕ) : ℝ :=
  rising (nu 10-nu D) k*rising (nu 10) (l+k)/
    (nu D*(Nat.factorial k:ℝ)*rising (nu D+1) (l+k))
def connA (D l k : ℕ) : ℝ := ((l:ℝ)+nu D)*connB D l k

theorem connA_is_source (D n k : ℕ) (hk : 2*k≤n) :
    connA D (n-2*k) k = connectionCoeff D n k := by
  unfold connA connB connectionCoeff
  rw [show n-2*k+k=n-k by omega]
  push_cast [Nat.cast_sub hk]
  ring

lemma connB_l_succ (D l k : ℕ) (hD : 4≤D) :
    connB D (l+1) k = (nu 10+(l:ℝ)+(k:ℝ))/(nu D+1+(l:ℝ)+(k:ℝ))*connB D l k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hμ : 0<nu D := by unfold nu; linarith
  have hden : nu D+1+(l:ℝ)+(k:ℝ) ≠ 0 := by positivity
  have hR : rising (nu D+1) (l+k)≠0 := ne_of_gt (rising_pos _ (by positivity) _)
  have hf : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold connB
  rw [show l+1+k=l+k+1 by omega,rising_end,rising_end]
  push_cast
  field_simp [ne_of_gt hμ,hden,hR,hf]
  ring

lemma connB_diag (D l k : ℕ) (hD : 4≤D) :
    connB D l (k+1) = (nu 10-nu D+(k:ℝ))/((k:ℝ)+1)*connB D (l+1) k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hμ : 0<nu D := by unfold nu; linarith
  have hR : rising (nu D+1) (l+1+k)≠0 := ne_of_gt (rising_pos _ (by positivity) _)
  have hf : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold connB
  rw [rising_end (nu 10-nu D) k,show l+(k+1)=l+1+k by omega,Nat.factorial_succ]
  push_cast
  have hk : ((k:ℝ)+1)≠0 := by positivity
  field_simp [ne_of_gt hμ,hR,hf,hk]
  ring

lemma connB_prev_l (D l k : ℕ) (hD : 4≤D) (hl : 1≤l) :
    connB D (l-1) k = (nu D+(l:ℝ)+(k:ℝ))/(nu 10+(l:ℝ)+(k:ℝ)-1)*connB D l k := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hlr : (1:ℝ)≤l := by exact_mod_cast hl
  have h := connB_l_succ D (l-1) k hD
  rw [Nat.sub_add_cancel hl] at h
  push_cast [Nat.cast_sub hl] at h
  have he1 : nu 10+((l:ℝ)-1)+(k:ℝ)=nu 10+(l:ℝ)+(k:ℝ)-1 := by ring
  have he2 : nu D+1+((l:ℝ)-1)+(k:ℝ)=nu D+(l:ℝ)+(k:ℝ) := by ring
  rw [he1,he2] at h
  rw [h]
  have hp : nu 10+(l:ℝ)+(k:ℝ)-1≠0 := by
    norm_num [nu]; linarith [show (0:ℝ)≤k by positivity]
  have hp' : nu D+(l:ℝ)+(k:ℝ)≠0 := by unfold nu; linarith [show (0:ℝ)≤k by positivity]
  field_simp [hp,hp']
  ring

lemma connB_prev_diag (D l k : ℕ) (hD : 4≤D) (hd10 : D<10) (hk : 1≤k) :
    connB D (l+1) (k-1) = (k:ℝ)/(nu 10-nu D+(k:ℝ)-1)*connB D l k := by
  have hDr : (D:ℝ)<10 := by exact_mod_cast hd10
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have h := connB_diag D l (k-1) hD
  rw [Nat.sub_add_cancel hk] at h
  push_cast [Nat.cast_sub hk] at h
  have he1 : nu 10-nu D+((k:ℝ)-1)=nu 10-nu D+(k:ℝ)-1 := by ring
  have he2 : (k:ℝ)-1+1=k := by ring
  rw [he1,he2] at h
  rw [h]
  have hp : nu 10-nu D+(k:ℝ)-1≠0 := by unfold nu; norm_num; linarith
  have hp' : (k:ℝ)≠0 := by linarith
  field_simp [hp,hp']
  ring

lemma connB_prev_k (D l k : ℕ) (hD : 4≤D) (hd10 : D<10) (hk : 1≤k) :
    connB D l (k-1) =
      (nu D+(l:ℝ)+(k:ℝ))/(nu 10+(l:ℝ)+(k:ℝ)-1) *
        ((k:ℝ)/(nu 10-nu D+(k:ℝ)-1))*connB D l k := by
  have h := connB_prev_l D (l+1) (k-1) hD (by omega)
  rw [Nat.add_sub_cancel] at h
  push_cast [Nat.cast_sub hk] at h
  rw [h,connB_prev_diag D l k hD hd10 hk]
  have he1 : nu D+((l:ℝ)+1)+((k:ℝ)-1)=nu D+(l:ℝ)+(k:ℝ) := by ring
  have he2 : nu 10+((l:ℝ)+1)+((k:ℝ)-1)-1=nu 10+(l:ℝ)+(k:ℝ)-1 := by ring
  rw [he1,he2]
  ring

/-- The triangular coefficient recurrence for Eq.33, obtained directly from
the standard unnormalized Gegenbauer recurrence in the two dimensions. -/
theorem connection_recurrence (D l k : ℕ) (hD : 4≤D) (hd10 : D<10)
    (hn : 0<l+2*k) :
    ((l:ℝ)+2*(k:ℝ))*connA D l k =
      ((l:ℝ)+2*(k:ℝ)-1+nu 10)*
        ((if l=0 then 0 else (l:ℝ)/((l:ℝ)-1+nu D)*connA D (l-1) k) +
         (if k=0 then 0 else ((l:ℝ)+2*nu D)/((l:ℝ)+1+nu D)*connA D (l+1) (k-1))) -
      ((l:ℝ)+2*(k:ℝ)+2*nu 10-2)*(if k=0 then 0 else connA D l (k-1)) := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hDr' : (D:ℝ)<10 := by exact_mod_cast hd10
  have hμ : 0<nu D := by unfold nu; linarith
  have hδ : 0<nu 10-nu D := by unfold nu; norm_num; linarith
  by_cases hl0 : l=0
  · subst l
    have hk : 1≤k := by omega
    have hk0 : k≠0 := by omega
    have hkr : (1:ℝ)≤k := by exact_mod_cast hk
    simp only [if_pos rfl,if_neg hk0,zero_add,Nat.cast_zero]
    unfold connA
    rw [connB_prev_diag D 0 k hD hd10 hk,connB_prev_k D 0 k hD hd10 hk]
    norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,add_zero,zero_mul,one_mul]
    have hh1 : nu 10-nu D+(k:ℝ)-1≠0 := by linarith
    have hh2 : nu 10+(k:ℝ)-1≠0 := by
        have ht : 0<nu 10 := by norm_num [nu]
        linarith
    have hh3 : 1+nu D≠0 := by linarith
    field_simp [hh1,hh2,hh3]
    <;> ring
  · have hl : 1≤l := by omega
    have hlr : (1:ℝ)≤l := by exact_mod_cast hl
    by_cases hk0 : k=0
    · subst k
      simp only [if_pos rfl,if_neg hl0,zero_mul,add_zero,mul_zero,sub_zero,Nat.cast_zero]
      unfold connA
      rw [connB_prev_l D l 0 hD hl]
      push_cast [Nat.cast_sub hl]
      norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,add_zero,zero_mul,one_mul]
      have hh1 : (l:ℝ)-1+nu D≠0 := by linarith
      have hh2 : nu 10+(l:ℝ)-1≠0 := by
        have ht : 0<nu 10 := by norm_num [nu]
        linarith
      field_simp [hh1,hh2]
      <;> ring
    · have hk : 1≤k := by omega
      have hkr : (1:ℝ)≤k := by exact_mod_cast hk
      simp only [if_neg hl0,if_neg hk0]
      unfold connA
      rw [connB_prev_l D l k hD hl,connB_prev_diag D l k hD hd10 hk,connB_prev_k D l k hD hd10 hk]
      push_cast [Nat.cast_sub hl]
      norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,add_zero,zero_mul,one_mul]
      have hh1 : (l:ℝ)-1+nu D≠0 := by linarith
      have hh2 : (l:ℝ)+1+nu D≠0 := by linarith
      have hh3 : nu 10-nu D+(k:ℝ)-1≠0 := by linarith
      have hh4 : nu 10+(l:ℝ)+(k:ℝ)-1≠0 := by
        have ht : 0<nu 10 := by norm_num [nu]
        linarith
      field_simp [hh1,hh2,hh3,hh4]
      <;> ring

#print axioms connA_is_source
#print axioms connection_recurrence
end
end VenezianoEndpoints
