import ConnStep
open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

lemma unG_sum_shift (D m : ℕ) (hD : 4≤D) (a : ℕ → ℝ)
    (hz : ∀ j≥m,a j=0) (x:ℝ) :
    x*(∑ j∈range (m+1),a j*(unG D j).eval x) =
    ∑ j∈range (m+1), ((if j=0 then 0 else liftU D (j-1)*a (j-1))+
      downU D (j+1)*a (j+1))*(unG D j).eval x := by
  let P:ℕ→ℝ:=fun j=>(unG D j).eval x
  let U:=liftU D
  let V:=downU D
  have hV0 : V 0=0 := by simp [V,downU]
  change x*(∑ j∈range (m+1),a j*P j) =
      ∑ j∈range (m+1), ((if j=0 then 0 else U (j-1)*a (j-1))+V (j+1)*a (j+1))*P j
  have hc : (∑ j∈range (m+1),a j*P j)=∑ j∈range m,a j*P j := by
    rw [sum_range_succ,hz m le_rfl,zero_mul,add_zero]
  have hu : (∑ j∈range (m+1),(if j=0 then 0 else U (j-1)*a (j-1))*P j)=
      ∑ j∈range m,U j*a j*P (j+1) := by
    rw [sum_range_succ']
    simp
  have hv : (∑ j∈range (m+1),V (j+1)*a (j+1)*P j)=
      ∑ j∈range m,V j*a j*P (j-1) := by
    have h := sum_range_succ' (fun j=>V j*a j*P (j-1)) (m+1)
    simp only [Nat.add_sub_cancel,hV0,zero_mul,add_zero] at h
    rw [←h,sum_range_succ _ (m+1),sum_range_succ _ m,hz m le_rfl,hz (m+1) (by omega)]
    simp
  rw [hc,mul_sum]
  simp only [add_mul,sum_add_distrib]
  rw [hu,hv,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  calc
    _ = a j*(x*P j) := by ring
    _ = _ := by
      change a j*(x*(unG D j).eval x)=_
      rw [unG_mul_x D j hD x]
      dsimp [U,V,P]
      ring

theorem conn_expansion (D n : ℕ) (hD : 4≤D) (hd10 : D<10) (x : ℝ) :
    (unG 10 n).eval x =
      ∑ j∈range (n+1),connAt D n j*(unG D j).eval x := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hμ : 0<nu D := by unfold nu; linarith
  induction n using Nat.twoStepInduction with
  | zero =>
    norm_num [connAt,connA,connB,rising,unG]
    exact (mul_inv_cancel₀ (ne_of_gt hμ)).symm
  | one =>
    norm_num [sum_range_succ,connAt,connA,connB,rising,unG]
    try rw [show nu 10=7/2 by norm_num [nu]]
    have hd : (D:ℝ)-3=2*nu D := by unfold nu; ring
    rw [hd]
    have hμ1 : 1+nu D≠0 := by linarith
    have hμ2 : nu D+1≠0 := by linarith
    field_simp [ne_of_gt hμ,hμ1,hμ2]
    ring
  | more n h0 h1 =>
    have he0 : (unG 10 n).eval x =
      ∑ j∈range (n+2+1),connAt D n j*(unG D j).eval x := by
      rw [h0]
      apply sum_subset (range_subset.mpr (by omega))
      intro j hj hnot
      have hj' : n<j := by simpa using hnot
      rw [connAt_support D n j hj',zero_mul]
    have he1 : (unG 10 (n+1)).eval x =
      ∑ j∈range (n+2+1),connAt D (n+1) j*(unG D j).eval x := by
      rw [h1]
      apply sum_subset (range_subset.mpr (by omega))
      intro j hj hnot
      have hj' : n+1<j := by simpa using hnot
      rw [connAt_support D (n+1) j hj',zero_mul]
    have hshift := unG_sum_shift D (n+2) hD (connAt D (n+1))
      (fun j hj=>connAt_support D _ _ (by omega)) x
    have hrec := congrArg (fun p:ℝ[X]=>p.eval x) (unG_recur_scaled 10 n)
    simp only [eval_mul,eval_C,eval_sub,eval_X,Nat.cast_ofNat] at hrec
    norm_num at hrec
    rw [he0,he1,hshift] at hrec
    apply mul_left_cancel₀ (a:=(n:ℝ)+2) (by positivity)
    calc
      _ = (2*(n:ℝ)+9)*(∑ j∈range (n+2+1),
          ((if j=0 then 0 else liftU D (j-1)*connAt D (n+1) (j-1))+
          downU D (j+1)*connAt D (n+1) (j+1))*(unG D j).eval x) -
        ((n:ℝ)+7)*(∑ j∈range (n+2+1),connAt D n j*(unG D j).eval x) := by
          linarith
      _ = _ := by
        rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
        apply sum_congr rfl
        intro j hj
        have h := connAt_step D n j hD hd10 (Nat.lt_succ_iff.mp (mem_range.mp hj))
        rw [←mul_assoc,←mul_assoc,←sub_mul,←h]
        ring

/-- Independently derived positive dimension connection, not a premise.
The finite spin-index expansion uses the actual Eq.33 coefficients. -/
theorem connection_preservation : connectionInput := by
  intro D N hD f hf
  obtain ⟨hd4,hd10⟩ := hD
  by_cases h : D=10
  · simpa [h] using hf
  have hlt : D<10 := by omega
  have hnorm : ∀ n<N, posN D N (gegen 10 n) := by
    intro n hn
    have hk := normK_pos 10 n (by decide)
    have hb := pos_sum (range (n+1)) (fun l x=>
      (connAt D n l*normK D l)*gegen D l x)
      (fun l hl=>pos_scale (pos_basis D N l (by have h:=mem_range.mp hl;omega))
        (mul_nonneg (connAt_nonneg D n l ⟨hd4,hd10⟩) (normK_pos D l hd4).le))
    have hs := pos_scale hb (show 0≤1/normK 10 n by positivity)
    convert hs using 1
    funext x
    have he := conn_expansion D n hd4 hlt x
    simp_rw [eval_unG D _ hd4,eval_unG 10 n (by decide)] at he
    have heq : (∑ l∈range (n+1), (connAt D n l*normK D l)*gegen D l x) =
      ∑ l∈range (n+1),connAt D n l*(normK D l*gegen D l x) := by
      apply sum_congr rfl
      intro l hl
      ring
    rw [heq,←he]
    field_simp [ne_of_gt hk]
  obtain ⟨a,ha,hea⟩ := hf
  have hs := pos_sum (range N) (fun l x=>a l*gegen 10 l x)
    (fun l hl => pos_scale (hnorm l (mem_range.mp hl)) (ha l (mem_range.mp hl)))
  convert hs using 1
  funext x
  exact hea x

#print axioms conn_expansion
#print axioms connection_preservation
end
end VenezianoEndpoints
