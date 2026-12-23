import PowerSeriesIdentity
import MonomialGlobal
import Eq35Bridge
open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- The WWZ rising-factorial polynomial evaluated at real angular argument. -/
theorem real_gen_identity (m:ℕ) (y:ℝ) :
    (∑ j∈range (m+1), (Nat.factorial m:ℝ)*(PS.G (m+1) |> PowerSeries.coeff ℚ (m-j) |> Rat.cast)/(Nat.factorial j:ℝ)*y^j) =
      ∏ j∈range m, (y+2*(j:ℝ)+1-(m:ℝ)) := by
  have h:=congrArg (fun p:ℚ[X] => (p.map (Rat.castHom ℝ)).eval y) (PS.genPoly_identity m)
  unfold PS.genPoly PS.prodPoly at h
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_prod,Polynomial.map_sub,eval_finset_sum,eval_prod,eval_mul,eval_sub,eval_C,eval_X,eval_pow] at h
  simp only [Rat.coe_castHom,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one] at h
  calc
    _ = ∏ j∈range m, (y-(2*(j:ℝ)+1-(m:ℝ))) := h
    _ = _ := by
      conv_lhs => rw [←prod_range_reflect (fun j:ℕ => y-(2*(j:ℝ)+1-(m:ℝ))) m]
      apply prod_congr rfl
      intro j hj
      have hm : j≤m-1 := by have := mem_range.mp hj; omega
      have hp : 1≤m := by have := mem_range.mp hj; omega
      push_cast [Nat.cast_sub hm,Nat.cast_sub hp]
      ring

def genAngular (N m:ℕ) (x:ℝ) : ℝ :=
  ∑ j∈range (m+1), (Nat.factorial m:ℝ)*(PowerSeries.coeff ℚ (m-j) (PS.G (m+1)):ℝ)/
    (Nat.factorial j:ℝ)*((N:ℝ)*x)^j

theorem residue_genAngular (N γ:ℕ) (hN:2*γ+1≤N) (x:ℝ) :
    residueAngular N γ x=genAngular N (N-2*γ-1) x/
      ((2:ℝ)^(N-2*γ-1)*(Nat.factorial (N+γ):ℝ)) := by
  unfold residueAngular genAngular
  rw [if_neg (not_lt_of_ge hN)]
  dsimp only
  rw [list_range_prod,real_gen_identity]
  congr 1
  apply prod_congr rfl
  intro j hj
  push_cast [Nat.cast_sub (show 2*γ≤N by omega),Nat.cast_sub (show 1≤N-2*γ by omega)]
  ring

def genProjected (N m l:ℕ) : ℝ :=
  ∑ j∈range (m+1), (Nat.factorial m:ℝ)*(PowerSeries.coeff ℚ (m-j) (PS.G (m+1)):ℝ)/
    (Nat.factorial j:ℝ)*(N:ℝ)^j*monAt 10 j l*normK 10 l

theorem angular_projection (N m:ℕ) (x:ℝ) :
    genAngular N m x=∑ l∈range (m+1),genProjected N m l*gegen 10 l x := by
  unfold genAngular genProjected
  simp_rw [mul_pow]
  have hmon (j:ℕ) (hj:j∈range (m+1)) : x^j=∑ l∈range (m+1),monAt 10 j l*(unG 10 l).eval x := by
    rw [monomial_expansion 10 j (by decide)]
    apply sum_subset (range_subset.mpr (by have := mem_range.mp hj; omega))
    intro l hl hn
    rw [monAt_support 10 j l (by simpa using hn),zero_mul]
  have he : (∑ j∈range (m+1),(Nat.factorial m:ℝ)*(PowerSeries.coeff ℚ (m-j) (PS.G (m+1)):ℝ)/(Nat.factorial j:ℝ)*((N:ℝ)^j*x^j)) =
      ∑ j∈range (m+1),(Nat.factorial m:ℝ)*(PowerSeries.coeff ℚ (m-j) (PS.G (m+1)):ℝ)/(Nat.factorial j:ℝ)*((N:ℝ)^j*∑ l∈range (m+1),monAt 10 j l*(unG 10 l).eval x) := by
    apply sum_congr rfl
    intro j hj
    rw [hmon j hj]
  rw [he]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [eval_unG 10 l (by decide)]
  ring

theorem actual_projection (N γ l:ℕ) (hN:2*γ+1≤N) (hl:l<N-2*γ) :
    realCoeffs 10 γ N l = genProjected N (N-2*γ-1) l/
      ((2:ℝ)^(N-2*γ-1)*(Nat.factorial (N+γ):ℝ)) := by
  let m:=N-2*γ-1
  let den:ℝ:=(2:ℝ)^m*(Nat.factorial (N+γ):ℝ)
  have hden : den≠0 := by dsimp [den]; positivity
  have hm : m+1=N-2*γ := by dsimp [m]; omega
  have hEq (x:ℝ) : (∑ l∈range (m+1),realCoeffs 10 γ N l*gegen 10 l x) =
      ∑ l∈range (m+1),(genProjected N m l/den)*gegen 10 l x := by
    calc
      _ = listExpansion 10 (residueCoeffs 10 N γ) x := by
        unfold listExpansion
        rw [coeff_length 10 N γ hN,←hm]
        rfl
      _ = residueAngular N γ x := exactResidueExpansion 10 N γ (by decide) x
      _ = genAngular N m x/den := residue_genAngular N γ hN x
      _ = _ := by rw [angular_projection,div_eq_mul_inv,sum_mul]; apply sum_congr rfl; intro j hj; ring
  exact expansion_unique 10 m (by decide) _ _ (fun x _ => hEq x) l (by omega)

#print axioms actual_projection
end
end VenezianoEndpoints
