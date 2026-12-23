import Residue
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

open scoped BigOperators Polynomial
open Finset Polynomial Set
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def gegenPoly (D : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => C (1/((n:ℝ)+(D:ℝ)-2)) *
      (C (2*(n:ℝ)+(D:ℝ)-1) * (X * gegenPoly D (n+1)) -
       C ((n:ℝ)+1) * gegenPoly D n)

theorem eval_gegenPoly (D n : ℕ) (x : ℝ) :
    (gegenPoly D n).eval x = gegen D n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gegenPoly,gegen]
  | one => simp [gegenPoly,gegen]
  | more n h0 h1 =>
    simp only [gegenPoly, gegen, eval_mul, eval_C, eval_X, eval_sub, h0,h1]
    ring

theorem gegenPoly_degree (D n : ℕ) (hD : 4 ≤ D) :
    (gegenPoly D n).natDegree = n ∧ gegenPoly D n ≠ 0 := by
  have hDr : (4:ℝ) ≤ D := by exact_mod_cast hD
  induction n using Nat.twoStepInduction with
  | zero => simp [gegenPoly]
  | one => simp [gegenPoly]
  | more n h0 h1 =>
    have h1D : (C (2*(n:ℝ)+(D:ℝ)-1) * (X * gegenPoly D (n+1))).natDegree = n+2 := by
      rw [natDegree_C_mul (by linarith [show (0:ℝ) ≤ n by positivity] : 2*(n:ℝ)+(D:ℝ)-1 ≠ 0), natDegree_X_mul h1.2, h1.1]
    have h0D : (C ((n:ℝ)+1) * gegenPoly D n).natDegree = n := by
      rw [natDegree_C_mul (by positivity : (n:ℝ)+1 ≠ 0),h0.1]
    have hlt : (C ((n:ℝ)+1) * gegenPoly D n).natDegree <
      (C (2*(n:ℝ)+(D:ℝ)-1) * (X * gegenPoly D (n+1))).natDegree := by omega
    have hd : (gegenPoly D (n+2)).natDegree = n+2 := by
      rw [gegenPoly,natDegree_C_mul (by exact one_div_ne_zero (by linarith [show (0:ℝ) ≤ n by positivity]) : (1:ℝ)/((n:ℝ)+(D:ℝ)-2) ≠ 0),
        natDegree_sub_eq_left_of_natDegree_lt hlt,h1D]
    refine ⟨hd,?_⟩
    intro hz
    rw [hz,natDegree_zero] at hd
    omega

/-- Uniqueness of arbitrary finite Gegenbauer coefficient vectors, proved using
strictly increasing polynomial degrees. -/
theorem poly_sum_unique (D N : ℕ) (hD : 4 ≤ D) (a b : ℕ → ℝ)
    (h : (∑ l ∈ range (N+1), C (a l) * gegenPoly D l) =
      ∑ l ∈ range (N+1), C (b l) * gegenPoly D l) :
    ∀ l ≤ N, a l = b l := by
  induction N with
  | zero =>
    have h' := congrArg (fun p : ℝ[X] => p.eval 0) h
    simp [gegenPoly] at h'
    intro l hl
    have : l=0 := by omega
    simpa [this] using h'
  | succ N ih =>
    have h' := congrArg (fun p : ℝ[X] => p.coeff (N+1)) h
    dsimp only at h'
    simp only [finset_sum_coeff, coeff_C_mul] at h'
    rw [sum_range_succ _ (N+1),sum_range_succ _ (N+1)] at h'
    have ha : (∑ l ∈ range (N+1), a l * (gegenPoly D l).coeff (N+1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by rw [(gegenPoly_degree D i hD).1]; exact mem_range.mp hi),mul_zero]
    have hb : (∑ l ∈ range (N+1), b l * (gegenPoly D l).coeff (N+1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by rw [(gegenPoly_degree D i hD).1]; exact mem_range.mp hi),mul_zero]
    rw [ha,hb,zero_add,zero_add] at h'
    have hc : (gegenPoly D (N+1)).coeff (N+1) ≠ 0 := by
      have hc0 := leadingCoeff_ne_zero.mpr (gegenPoly_degree D (N+1) hD).2
      unfold leadingCoeff at hc0
      rwa [(gegenPoly_degree D (N+1) hD).1] at hc0
    have hlast : a (N+1) = b (N+1) := (mul_right_cancel₀ hc h')
    have hs : (∑ l ∈ range (N+1), C (a l) * gegenPoly D l) =
        ∑ l ∈ range (N+1), C (b l) * gegenPoly D l := by
      rw [sum_range_succ _ (N+1),sum_range_succ _ (N+1),hlast] at h
      exact add_right_cancel h
    intro l hl
    by_cases eq : l=N+1
    · simpa [eq] using hlast
    · exact ih hs l (by omega)


/-- Any two real expansions agreeing on the full physical interval have
identical coefficients in all degrees. -/
theorem expansion_unique (D N : ℕ) (hD : 4 ≤ D) (a b : ℕ → ℝ)
    (h : ∀ x ∈ Icc (-1:ℝ) 1,
      (∑ l ∈ range (N+1), a l*gegen D l x) =
      ∑ l ∈ range (N+1), b l*gegen D l x) :
    ∀ l ≤ N, a l=b l := by
  let p : ℝ[X] := ∑ l ∈ range (N+1), C (a l)*gegenPoly D l
  let q : ℝ[X] := ∑ l ∈ range (N+1), C (b l)*gegenPoly D l
  have he : p=q := by
    apply eq_of_infinite_eval_eq
    apply (Icc_infinite (by norm_num : (-1:ℝ)<1)).mono
    intro x hx
    change p.eval x=q.eval x
    simp only [p,q,eval_finset_sum,eval_mul,eval_C,eval_gegenPoly]
    exact h x hx
  exact poly_sum_unique D N hD a b he

#print axioms expansion_unique
end
end VenezianoEndpoints
