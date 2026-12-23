import Basis
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem gegen_parity (D n : ℕ) (x : ℝ) :
    gegen D n (-x) = (-1:ℝ)^n*gegen D n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gegen]
  | one => simp [gegen]
  | more n h0 h1 =>
    rw [gegen,gegen,h0,h1,pow_succ,pow_succ]
    ring

lemma list_range_prod (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  rw [← List.prod_toFinset f List.nodup_range]
  congr 1
  ext j
  simp

theorem angular_parity_two (N : ℕ) (hN : 5 ≤ N) (x : ℝ) :
    residueAngular N 2 (-x) = (-1:ℝ)^(N-5)*residueAngular N 2 x := by
  unfold residueAngular
  simp only [if_neg (not_lt_of_ge hN)]
  rw [show N-2*2-1=N-5 by omega]
  rw [←mul_div_assoc]
  norm_num only [Nat.cast_ofNat]
  rw [list_range_prod,list_range_prod]
  congr 1
  calc
    _ = ∏ j ∈ range (N-5), (-1:ℝ)*(2*(2+1+((N-5-1-j:ℕ):ℝ))-(N:ℝ)+(N:ℝ)*x) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hn6 : 6 ≤ N := by omega
      have hj6 : j ≤ N-5-1 := by omega
      push_cast [Nat.cast_sub (show 5≤N by omega),Nat.cast_sub (show 1≤N-5 by omega),Nat.cast_sub hj6]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_range,prod_range_reflect (fun j => 2*(2+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x) (N-5)]
      norm_num

theorem inactive_actual (D : ℕ) (hD : 4 ≤ D) : InactiveZero (realCoeffs D) := by
  intro N l hna
  by_cases hN : N < 5
  · unfold realCoeffs coeffQ residueCoeffs
    simp [hN]
  by_cases hL : N-5 < l
  · unfold realCoeffs
    rw [coeff_degree_zero D 2 N l (by omega)]
    norm_num
  have hN' : 5 ≤ N := Nat.le_of_not_gt hN
  have hl' : l ≤ N-5 := Nat.le_of_not_gt hL
  have hpar : l%2 ≠ (N-1)%2 := fun h => hna ⟨hN',hl',h⟩
  have hbits : l%2 ≠ (N-5)%2 := by omega
  let g := realCoeffs D 2 N
  have he (x : ℝ) : residueAngular N 2 x = ∑ j ∈ range N, g j*gegen D j x := by
    rw [angular_is_physical]
    exact exactResidueExpansion_full D N 2 hD x
  have heq (x : ℝ) : (∑ j ∈ range N, ((-1:ℝ)^j*g j)*gegen D j x) =
      ∑ j ∈ range N, ((-1:ℝ)^(N-5)*g j)*gegen D j x := by
    calc
      _ = ∑ j ∈ range N, g j*gegen D j (-x) := by
        apply sum_congr rfl
        intro j hj
        rw [gegen_parity]
        ring
      _ = _ := by
        rw [←he (-x),angular_parity_two N hN' x,he x,mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
  have hnid : N-1+1=N := by omega
  have heq' : ∀ x ∈ Set.Icc (-1:ℝ) 1,
    (∑ j ∈ range (N-1+1), ((-1:ℝ)^j*g j)*gegen D j x) =
      ∑ j ∈ range (N-1+1), ((-1:ℝ)^(N-5)*g j)*gegen D j x := by
    intro x hx
    rw [hnid]
    exact heq x
  have h := expansion_unique D (N-1) hD
    (fun j => (-1:ℝ)^j*g j) (fun j => (-1:ℝ)^(N-5)*g j) heq' l (by omega)
  have hsign : (-1:ℝ)^l ≠ (-1:ℝ)^(N-5) := by
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=ℝ) (N-5)]
    obtain ha | ha := Nat.mod_two_eq_zero_or_one l <;>
    obtain hb | hb := Nat.mod_two_eq_zero_or_one (N-5) <;>
    simp_all <;> norm_num
  change g l=0
  exact (mul_eq_mul_right_iff.mp h).resolve_left hsign

#print axioms inactive_actual
end
end VenezianoEndpoints
