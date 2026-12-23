import MonomialProjection

open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

lemma monAt_support (D n l : ℕ) (h:n<l) : monAt D n l=0 := by
  rw [monAt,if_neg (fun hh=>not_le_of_gt h hh.1)]

theorem monAt_step (D n l : ℕ) (hD : 4≤D) (hl : l≤n+1) :
    monAt D (n+1) l =
      (if l=0 then 0 else liftU D (l-1)*monAt D n (l-1)) +
      downU D (l+1)*monAt D n (l+1) := by
  by_cases hp:l%2=(n+1)%2
  · let k:ℕ:=(n+1-l)/2
    have hk:l+2*k=n+1 := by dsimp[k];omega
    have he : monAt D (n+1) l=monA D l k := by simp [monAt,hl,hp,k]
    have hu : (if l=0 then 0 else liftU D (l-1)*monAt D n (l-1)) =
      if l=0 then 0 else liftU D (l-1)*monA D (l-1) k := by
      by_cases h0:l=0
      · simp [h0]
      · have h1:l-1≤n := by omega
        have h2:(l-1)%2=n%2 := by omega
        have h3:(n-(l-1))/2=k := by omega
        rw [if_neg h0,if_neg h0,monAt,if_pos ⟨h1,h2⟩,h3]
    have hd : monAt D n (l+1)=if k=0 then 0 else monA D (l+1) (k-1) := by
      by_cases h0:k=0
      · have h : ¬(l+1≤n) := by omega
        rw [monAt,if_neg (fun hh=>h hh.1),if_pos h0]
      · have h1:l+1≤n := by omega
        have h2:(l+1)%2=n%2 := by omega
        have h3:(n-(l+1))/2=k-1 := by omega
        rw [monAt,if_pos ⟨h1,h2⟩,h3,if_neg h0]
    rw [he,hu,hd]
    have hr := monA_rec D l k hD (by omega)
    by_cases hk0:k=0 <;> simpa [hk0] using hr
  · have h0 : monAt D (n+1) l=0 := by rw [monAt,if_neg (fun hh=>hp hh.2)]
    have hD0 : monAt D n (l+1)=0 := by
      have h:(l+1)%2≠n%2 := by omega
      rw [monAt,if_neg (fun hh=>h hh.2)]
    rw [h0,hD0]
    by_cases hl0:l=0
    · simp [hl0]
    · have hp' : (l-1)%2≠n%2 := by omega
      rw [if_neg hl0,monAt,if_neg (fun hh=>hp' hh.2)]
      simp

theorem monomial_expansion (D n : ℕ) (hD : 4≤D) (x:ℝ) :
    x^n=∑ l∈range (n+1),monAt D n l*(unG D l).eval x := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  have hν : 0<nu D := by unfold nu; linarith
  induction n with
  | zero =>
    norm_num [monAt,monA,rising,unG,sum_range_succ]
    field_simp [ne_of_gt hν]
  | succ n ih =>
    have hE : x^n=∑ l∈range (n+1+1),monAt D n l*(unG D l).eval x := by
      rw [ih]
      conv_rhs => rw [sum_range_succ]
      rw [monAt_support D n (n+1) (by omega)]
      ring
    rw [pow_succ',hE,unG_sum_shift D (n+1) hD (monAt D n)
      (fun j hj => monAt_support D n j (by omega)) x]
    apply sum_congr rfl
    intro l hl
    rw [monAt_step D n l hD (Nat.lt_succ_iff.mp (mem_range.mp hl))]

/-- All-degree exact polynomial-to-normalized-Gegenbauer projection. -/
def projectCoeff (D : ℕ) (p : ℝ[X]) (l : ℕ) : ℝ :=
  normK D l*(∑ j∈range (p.natDegree+1), p.coeff j*monAt D j l)

theorem polynomial_projection (D : ℕ) (p : ℝ[X]) (hD : 4≤D) (x:ℝ) :
    p.eval x=∑ l∈range (p.natDegree+1),projectCoeff D p l*gegen D l x := by
  let m:=p.natDegree
  have hp : p.eval x=∑ j∈range (m+1),p.coeff j*x^j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    rfl
  rw [hp]
  have he (j:ℕ) (hj:j≤m) :
      x^j=∑ l∈range (m+1),monAt D j l*(unG D l).eval x := by
    rw [monomial_expansion D j hD]
    apply sum_subset (range_subset.mpr (by omega))
    intro l hl hnot
    have h:j<l := by simpa using hnot
    rw [monAt_support D j l h,zero_mul]
  have he' : (∑ j∈range (m+1),p.coeff j*x^j)=
      ∑ j∈range (m+1),p.coeff j*∑ l∈range (m+1),monAt D j l*(unG D l).eval x := by
    apply sum_congr rfl
    intro j hj
    rw [he j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [he']
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  unfold projectCoeff
  rw [eval_unG D l hD,mul_sum,sum_mul]
  change (∑ j∈range (m+1), _) = ∑ j∈range (m+1), _
  apply sum_congr rfl
  intro j hj
  ring

#print axioms monomial_expansion
#print axioms polynomial_projection
end
end VenezianoEndpoints
