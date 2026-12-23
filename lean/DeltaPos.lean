import DerivativePos

open scoped BigOperators Polynomial
open Finset Polynomial Set
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

lemma pos_zero (D N : ℕ) : posN D N (fun _=>0) := by
  exact ⟨fun _=>0,by simp,by simp⟩

lemma pos_basis (D N n : ℕ) (hn : n<N) : posN D N (gegen D n) := by
  refine ⟨fun l=>if l=n then 1 else 0,?_,?_⟩
  · intro l hl
    dsimp only
    split <;> norm_num
  · intro x
    rw [sum_eq_single n]
    · simp
    · intro b hb hbn; simp [hbn]
    · intro h; exact False.elim (h (mem_range.mpr hn))

lemma pos_sum {D N : ℕ} {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (h : ∀ i∈s,posN D N (f i)) : posN D N (fun x=>∑ i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pos_zero D N
  | @insert i s hi ih =>
    have hs : ∀ j∈s,posN D N (f j) := fun j hj=>h j (mem_insert_of_mem hj)
    simpa only [sum_insert hi] using pos_add (h i (mem_insert_self i s)) (ih hs)

theorem derivative_unG_pos (D N n : ℕ) (hD : 4≤D) (hn : n<N) :
    posN D N (fun x=>(derivative (unG D n)).eval x) := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  induction n using Nat.twoStepInduction with
  | zero => simpa [unG] using pos_zero D N
  | one =>
    have h := pos_scale (pos_basis D N 0 (by omega)) (show 0≤(D:ℝ)-3 by linarith)
    simpa [unG,gegen,derivative_mul] using h
  | more n h0 h1 =>
    have hA := (derivative_pairs D n).1
    unfold pairA at hA
    have hh : 0≤(2*(n:ℝ)+(D:ℝ)-1)*normK D (n+1) :=
      mul_nonneg (by linarith [show (0:ℝ)≤n by positivity]) (normK_pos D _ hD).le
    have h := pos_add (pos_scale (pos_basis D N (n+1) (by omega)) hh) (h0 (by omega))
    convert h using 1
    funext x
    rw [hA,eval_add,eval_mul,eval_C,eval_unG D _ hD]
    ring

theorem normalized_poly (D n : ℕ) (hD : 4≤D) : unG D n = C (normK D n)*gegenPoly D n := by
  apply eq_of_infinite_eval_eq
  apply (Icc_infinite (by norm_num : (-1:ℝ)<1)).mono
  intro x hx
  simp [eval_unG D n hD,eval_gegenPoly]

theorem derivative_basis_pos (D N n : ℕ) (hD : 4≤D) (hn : n<N) :
    posN D N (fun x=>(derivative (gegenPoly D n)).eval x) := by
  have h0 := derivative_unG_pos D N n hD hn
  have hk := normK_pos D n hD
  have h := pos_scale h0 (show 0≤1/normK D n by positivity)
  convert h using 1
  funext x
  rw [normalized_poly D n hD,derivative_C_mul,eval_mul,eval_C]
  field_simp [ne_of_gt (normK_pos D n hD)]

theorem derivative_cone_pos (D N : ℕ) (hD : 4≤D) (p : ℝ[X])
    (hp : posN D N (fun x=>p.eval x)) :
    posN D N (fun x=>(derivative p).eval x) := by
  obtain ⟨a,ha,he⟩ := hp
  have hp' : p=∑ l∈range N,C (a l)*gegenPoly D l := by
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite (by norm_num : (-1:ℝ)<1)).mono
    intro x hx
    change p.eval x=(∑ l∈range N,C (a l)*gegenPoly D l).eval x
    simp only [eval_finset_sum,eval_mul,eval_C,eval_gegenPoly]
    exact he x
  rw [hp',derivative_sum]
  simp_rw [derivative_C_mul,eval_finset_sum,eval_mul,eval_C]
  exact pos_sum _ _ (fun l hl=>pos_scale (derivative_basis_pos D N l hD (mem_range.mp hl)) (ha l (mem_range.mp hl)))

theorem iterate_derivative_cone_pos (D N : ℕ) (hD : 4≤D) (p : ℝ[X])
    (hp : posN D N (fun x=>p.eval x)) (n : ℕ) :
    posN D N (fun x=>((derivative^[n]) p).eval x) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_cone_pos D N hD _ ih

theorem taylor_monomial (i m : ℕ) (him : i≤m) (a x h : ℝ) :
    (C a*X^i).eval (x+h) =
      ∑ j∈range (m+1), (h^j/(Nat.factorial j:ℝ))*((derivative^[j]) (C a*X^i)).eval x := by
  simp only [eval_mul,eval_C,eval_pow,eval_X,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul]
  rw [add_comm x h,add_pow,mul_sum]
  have he : (∑ j∈range (i+1), a*(h^j*x^(i-j)*(Nat.choose i j:ℝ))) =
      ∑ j∈range (i+1), h^j/(Nat.factorial j:ℝ)*(a*((Nat.descFactorial i j:ℝ)*x^(i-j))) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hj0 : (Nat.factorial j:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
    ring
  rw [he]
  apply sum_subset (range_subset.mpr (by omega))
  intro j hj hnot
  have hj' : i<j := by simpa using hnot
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj']
  norm_num

theorem polynomial_taylor (p : ℝ[X]) (x h : ℝ) :
    p.eval (x+h) =
      ∑ j∈range (p.natDegree+1), (h^j/(Nat.factorial j:ℝ))*((derivative^[j]) p).eval x := by
  let m:=p.natDegree
  have hp := p.as_sum_range_C_mul_X_pow
  change p.eval (x+h)=∑ j∈range (m+1), (h^j/(Nat.factorial j:ℝ))*((derivative^[j]) p).eval x
  rw [hp]
  simp only [eval_finset_sum,iterate_derivative_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact taylor_monomial i m (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi)) (p.coeff i) x h

theorem delta_poly_cone_pos (D N : ℕ) (hD : 4≤D) (p : ℝ[X])
    (hp : posN D N (fun x=>p.eval x)) :
    posN D N (delta N (fun x=>p.eval x)) := by
  let h:ℝ:=2/(N:ℝ)
  let m:=p.natDegree
  have hh : 0≤h := by dsimp[h]; positivity
  have ht (x : ℝ) : delta N (fun x=>p.eval x) x =
      ∑ j∈range m, ((h^(j+1)+(-h)^(j+1))/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x := by
    unfold delta
    change p.eval (x+h)-2*p.eval x+p.eval (x-h)=_
    rw [sub_eq_add_neg x h,polynomial_taylor p x h,polynomial_taylor p x (-h)]
    rw [sum_range_succ' _ m,sum_range_succ' _ m]
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Function.iterate_zero_apply,one_mul]
    have he : (∑ j∈range m, ((h^(j+1)/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x+
        ((-h)^(j+1)/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x)) =
      ∑ j∈range m, ((h^(j+1)+(-h)^(j+1))/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x := by
      apply sum_congr rfl
      intro j hj
      ring
    -- Collect the two constant terms and cancel -2p(x).
    rw [←he,sum_add_distrib]
    ring
  have h := pos_sum (range m) (fun j x=>((h^(j+1)+(-h)^(j+1))/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x)
    (fun j hj => by
      apply pos_scale (iterate_derivative_cone_pos D N hD p hp (j+1))
      apply div_nonneg _ (by positivity)
      rw [neg_eq_neg_one_mul,mul_pow]
      obtain hsign|hsign := neg_one_pow_eq_or ℝ (j+1) <;> rw [hsign] <;> nlinarith [pow_nonneg hh (j+1)])
  convert h using 1
  funext x
  exact ht x

theorem delta_preservation : deltaPreservesInput := by
  intro N hN f hf
  obtain ⟨a,ha,hea⟩ := hf
  let p : ℝ[X] := ∑ l∈range N, C (a l)*gegenPoly 10 l
  have he : f=(fun x=>p.eval x) := by
    funext x
    simp only [p,eval_finset_sum,eval_mul,eval_C,eval_gegenPoly]
    exact hea x
  have hpos : posN 10 N (fun x=>p.eval x) := by rw [←he]; exact ⟨a,ha,hea⟩
  rw [he]
  exact delta_poly_cone_pos 10 N (by decide) p hpos

#print axioms derivative_cone_pos
#print axioms polynomial_taylor
#print axioms delta_preservation
end
end VenezianoEndpoints
