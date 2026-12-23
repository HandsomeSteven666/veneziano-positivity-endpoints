import DeltaPos

open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def deltaPoly (N : ℕ) (p : ℝ[X]) : ℝ[X] :=
  let h:ℝ:=2/(N:ℝ)
  ∑ j∈range p.natDegree, C ((h^(j+1)+(-h)^(j+1))/(Nat.factorial (j+1):ℝ))*
    (derivative^[j+1]) p

theorem deltaPoly_eval (N : ℕ) (p : ℝ[X]) (x : ℝ) :
    delta N (fun x=>p.eval x) x = (deltaPoly N p).eval x := by
  let h:ℝ:=2/(N:ℝ)
  let m:=p.natDegree
  unfold delta deltaPoly
  change p.eval (x+h)-2*p.eval x+p.eval (x-h)=_
  rw [sub_eq_add_neg x h,polynomial_taylor p x h,polynomial_taylor p x (-h)]
  rw [sum_range_succ' _ m,sum_range_succ' _ m]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Function.iterate_zero_apply,one_mul,eval_finset_sum,eval_mul,eval_C]
  have he : (∑ j∈range m, ((h^(j+1)/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x+
      ((-h)^(j+1)/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x)) =
    ∑ j∈range m, ((h^(j+1)+(-h)^(j+1))/(Nat.factorial (j+1):ℝ))*((derivative^[j+1]) p).eval x := by
    apply sum_congr rfl
    intro j hj
    ring
  rw [←he,sum_add_distrib]
  ring

theorem deltaPoly_degree (N : ℕ) (p : ℝ[X]) :
    (deltaPoly N p).natDegree ≤ p.natDegree-1 := by
  unfold deltaPoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative p (j+1)).trans (by omega))

theorem delta_nilpotent (N m : ℕ) (p : ℝ[X]) (hp : p.natDegree<m) :
    (delta N)^[m] (fun x=>p.eval x) = fun _=>0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have he : delta N (fun x=>p.eval x) = fun x=>(deltaPoly N p).eval x := by
      funext x
      exact deltaPoly_eval N p x
    rw [he]
    by_cases hm : m=0
    · subst m
      have hd : p.natDegree=0 := by omega
      simp [deltaPoly,hd]
    · exact ih (deltaPoly N p) (by have hd := deltaPoly_degree N p; omega)

theorem delta_iter_pos (N k : ℕ) (hN : 6≤N) (f : ℝ → ℝ) (hf : posN 10 N f) :
    posN 10 N ((delta N)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact delta_preservation N hN _ ih

theorem delta_iter_sub (N k : ℕ) (c : ℝ) (f g : ℝ → ℝ) :
    (delta N)^[k] (fun x=>c*f x-g x) =
      fun x=>c*((delta N)^[k] f) x-((delta N)^[k] g) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext x
    unfold delta
    ring

/-- If Eq.35 holds, then ordinary Veneziano positivity at D=10 is already
a consequence of it: the positive finite-difference operator is nilpotent
on the polynomial residue, so the inverse of cI-delta is a finite positive sum. -/
theorem base_from_eq35 (heq : eq35Input) : baseVenezianoInput := by
  intro N hN
  let f:=residueAngular N 0
  let c:ℝ:=256*(N:ℝ)
  have hc : 0<c := by
    dsimp [c]
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    positivity
  have hgap : posN 10 N (fun x=>c*f x-delta N f x) := heq N hN
  let p:ℝ[X]:=∑ l∈range N,C (realCoeffs 10 0 N l)*gegenPoly 10 l
  have he : f=(fun x=>p.eval x) := by
    funext x
    dsimp [f,p]
    rw [angular_is_physical,exactResidueExpansion_full 10 N 0 (by decide)]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_gegenPoly]
  have hp : p.natDegree<N := by
    have h : p.natDegree≤N-1 := by
      unfold p
      apply natDegree_sum_le_of_forall_le
      intro l hl
      exact (natDegree_C_mul_le _ _).trans (by rw [(gegenPoly_degree 10 l (by decide)).1]; exact (Nat.le_sub_one_of_lt (mem_range.mp hl)))
    omega
  have hnil : (delta N)^[N] f=fun _=>0 := by
    rw [he]
    exact delta_nilpotent N N p hp
  have hback : ∀ k≤N, posN 10 N ((delta N)^[N-k] f) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Nat.sub_zero,hnil]
      exact pos_zero 10 N
    | succ k ih =>
      intro hk
      have hk' : k≤N := by omega
      let j:=N-(k+1)
      have hj : j+1=N-k := by dsimp [j]; omega
      have hnext := ih hk'
      rw [←hj] at hnext
      have hcur := delta_iter_pos N j hN _ hgap
      rw [delta_iter_sub,←Function.iterate_succ_apply] at hcur
      have hsum := pos_add hcur hnext
      have hscale := pos_scale hsum (show 0≤1/c by positivity)
      change posN 10 N ((delta N)^[j] f)
      convert hscale using 1
      funext x
      have hc0 := ne_of_gt hc
      field_simp [hc0]
  simpa using hback N le_rfl

#print axioms delta_nilpotent
#print axioms base_from_eq35
end
end VenezianoEndpoints
