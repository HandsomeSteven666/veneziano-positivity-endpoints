import ConnectionRec
open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def connAt (D n l : ℕ) : ℝ :=
  if l≤n ∧ l%2=n%2 then connA D l ((n-l)/2) else 0

def liftU (D l : ℕ) : ℝ := ((l:ℝ)+1)/(2*(l:ℝ)+(D:ℝ)-3)
def downU (D l : ℕ) : ℝ :=
  if l=0 then 0 else ((l:ℝ)+(D:ℝ)-4)/(2*(l:ℝ)+(D:ℝ)-3)

lemma connAt_support (D n l : ℕ) (h : n<l) : connAt D n l=0 := by
  simp [connAt,not_le_of_gt h]

lemma connAt_nonneg (D n l : ℕ) (hD : validDim D) : 0≤connAt D n l := by
  unfold connAt
  split
  · rename_i h
    have hk : 2*((n-l)/2)≤n := by omega
    have he : n-2*((n-l)/2)=l := by omega
    have hh := connA_is_source D n ((n-l)/2) hk
    rw [he] at hh
    rw [hh]
    exact connection_coeff_nonneg D n _ hD (by omega)
  · norm_num

theorem unG_mul_x (D l : ℕ) (hD : 4≤D) (x : ℝ) :
    x*(unG D l).eval x =
      liftU D l*(unG D (l+1)).eval x+downU D l*(unG D (l-1)).eval x := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  cases l with
  | zero =>
    simp [unG,liftU,downU]
    have h : (D:ℝ)-3≠0 := by linarith
    field_simp
  | succ l =>
    have he := congrArg (fun p : ℝ[X] => p.eval x) (unG_recur_scaled D l)
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X] at he
    unfold liftU downU
    simp only [if_neg (Nat.succ_ne_zero l),Nat.succ_sub_one]
    push_cast
    have hp : 2*(l:ℝ)+(D:ℝ)-1≠0 := by linarith [show (0:ℝ)≤l by positivity]
    have hU : (2*((l:ℝ)+1)+(D:ℝ)-3)=2*(l:ℝ)+(D:ℝ)-1 := by ring
    rw [hU]
    field_simp [hp]
    linear_combination -he

theorem connAt_step (D n l : ℕ) (hD : 4≤D) (hd10 : D<10) (hl : l≤n+2) :
    ((n:ℝ)+2)*connAt D (n+2) l =
      (2*(n:ℝ)+9)*
        ((if l=0 then 0 else liftU D (l-1)*connAt D (n+1) (l-1))+
          downU D (l+1)*connAt D (n+1) (l+1)) -
      ((n:ℝ)+7)*connAt D n l := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  by_cases hpar : l%2=(n+2)%2
  · let k:ℕ:=(n+2-l)/2
    have hnk : l+2*k=n+2 := by dsimp[k]; omega
    have htarget : connAt D (n+2) l=connA D l k := by simp [connAt,hl,hpar,k]
    have hup : (if l=0 then 0 else liftU D (l-1)*connAt D (n+1) (l-1)) =
        (if l=0 then 0 else liftU D (l-1)*connA D (l-1) k) := by
      by_cases hl0:l=0
      · simp [hl0]
      · have h1:l-1≤n+1 := by omega
        have h2:(l-1)%2=(n+1)%2 := by omega
        have h3:(n+1-(l-1))/2=k := by omega
        simp [hl0,connAt,h1,h2,h3]
    have hdown : connAt D (n+1) (l+1) =
        if k=0 then 0 else connA D (l+1) (k-1) := by
      by_cases hk:k=0
      · have h : ¬ (l+1≤n+1) := by omega
        rw [connAt,if_neg (fun hh => h hh.1),if_pos hk]
      · have h1:l+1≤n+1 := by omega
        have h2:(l+1)%2=(n+1)%2 := by omega
        have h3:(n+1-(l+1))/2=k-1 := by omega
        rw [connAt,if_pos ⟨h1,h2⟩,if_neg hk,h3]
    have hprev : connAt D n l =
        if k=0 then 0 else connA D l (k-1) := by
      by_cases hk:k=0
      · have h : ¬ (l≤n) := by omega
        rw [connAt,if_neg (fun hh => h hh.1),if_pos hk]
      · have h1:l≤n := by omega
        have h2:l%2=n%2 := by omega
        have h3:(n-l)/2=k-1 := by omega
        rw [connAt,if_pos ⟨h1,h2⟩,if_neg hk,h3]
    rw [htarget,hup,hdown,hprev]
    have hr := connection_recurrence D l k hD hd10 (by omega)
    have hnr : (l:ℝ)+2*(k:ℝ)=(n:ℝ)+2 := by exact_mod_cast hnk
    rw [hnr] at hr
    have hupE :
        (if l=0 then 0 else liftU D (l-1)*connA D (l-1) k) =
        (1/2:ℝ)*(if l=0 then 0 else (l:ℝ)/((l:ℝ)-1+nu D)*connA D (l-1) k) := by
      by_cases hl0:l=0
      · simp [hl0]
      · have hl' : 1≤l := by omega
        have hlr : (1:ℝ)≤l := by exact_mod_cast hl'
        rw [if_neg hl0,if_neg hl0]
        unfold liftU nu
        push_cast [Nat.cast_sub hl']
        have he : 2*((l:ℝ)-1)+(D:ℝ)-3=2*((l:ℝ)-1+((D:ℝ)-3)/2) := by ring
        rw [he]
        have hp : (l:ℝ)-1+((D:ℝ)-3)/2 ≠ 0 := by linarith
        generalize hz : (l:ℝ)-1+((D:ℝ)-3)/2=z at *
        field_simp [hp] <;> ring <;> simp
    have hdownE :
        downU D (l+1)*(if k=0 then 0 else connA D (l+1) (k-1)) =
        (1/2:ℝ)*(if k=0 then 0 else ((l:ℝ)+2*nu D)/((l:ℝ)+1+nu D)*connA D (l+1) (k-1)) := by
      by_cases hk0:k=0
      · simp [hk0]
      · rw [if_neg hk0,if_neg hk0]
        unfold downU nu
        simp only [if_neg (Nat.succ_ne_zero l)]
        push_cast
        have he : 2*((l:ℝ)+1)+(D:ℝ)-3=2*((l:ℝ)+1+((D:ℝ)-3)/2) := by ring
        rw [he]
        have hp : (l:ℝ)+1+((D:ℝ)-3)/2 ≠ 0 := by linarith [show (0:ℝ)≤l by positivity]
        generalize hz : (l:ℝ)+1+((D:ℝ)-3)/2=z at *
        field_simp [hp] <;> ring <;> simp
    rw [hupE,hdownE]
    rw [show 2*(n:ℝ)+9=2*((n:ℝ)+2-1+nu 10) by norm_num [nu]; ring,
      show (n:ℝ)+7=(n:ℝ)+2+2*nu 10-2 by norm_num [nu]; ring]
    convert hr using 1
    ring
  · have ht : connAt D (n+2) l=0 := by rw [connAt,if_neg (fun h=>hpar h.2)]
    have hd : connAt D (n+1) (l+1)=0 := by
      have h : (l+1)%2≠(n+1)%2 := by omega
      rw [connAt,if_neg (fun hh=>h hh.2)]
    have hp : connAt D n l=0 := by
      have h : l%2≠n%2 := by omega
      rw [connAt,if_neg (fun hh=>h hh.2)]
    rw [ht,hd,hp]
    by_cases hl0:l=0
    · simp [hl0]
    · have h : (l-1)%2≠(n+1)%2 := by omega
      have hu : connAt D (n+1) (l-1)=0 := by rw [connAt,if_neg (fun hh=>h hh.2)]
      simp [hl0,hu]

#print axioms unG_mul_x
#print axioms connAt_step
end
end VenezianoEndpoints
