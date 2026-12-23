import BasePos
import Mathlib.Algebra.Polynomial.Derivative

open scoped BigOperators Polynomial
open Finset Polynomial
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- Unnormalized Gegenbauer polynomials for nu=(D-3)/2. -/
def unG (D : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C ((D:ℝ)-3)*X
  | n+2 => C (1/((n:ℝ)+2)) *
      (C (2*(n:ℝ)+(D:ℝ)-1)*(X*unG D (n+1))-
       C ((n:ℝ)+(D:ℝ)-3)*unG D n)

def normK (D : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (((n:ℝ)+(D:ℝ)-3)/((n:ℝ)+1))*normK D n

theorem normK_pos (D n : ℕ) (hD : 4≤D) : 0<normK D n := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  induction n with
  | zero => norm_num [normK]
  | succ n ih =>
    rw [normK]
    exact mul_pos (div_pos (by linarith [show (0:ℝ)≤n by positivity]) (by positivity)) ih

theorem eval_unG (D n : ℕ) (hD : 4≤D) (x : ℝ) :
    (unG D n).eval x = normK D n*gegen D n x := by
  have hDr : (4:ℝ)≤D := by exact_mod_cast hD
  induction n using Nat.twoStepInduction with
  | zero => simp [unG,normK,gegen]
  | one => simp [unG,normK,gegen]
  | more n h0 h1 =>
    simp only [unG,eval_mul,eval_C,eval_X,eval_sub,h0,h1,gegen]
    simp only [normK]
    push_cast
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have hd : (n:ℝ)+(D:ℝ)-2 ≠ 0 := by linarith [show (0:ℝ)≤n by positivity]
    field_simp [h1,h2,hd]
    ring

theorem derivative_unG_recurrence (D n : ℕ) :
    derivative (unG D (n+2)) =
      C (1/((n:ℝ)+2)) *
      (C (2*(n:ℝ)+(D:ℝ)-1)*(unG D (n+1)+X*derivative (unG D (n+1)))-
       C ((n:ℝ)+(D:ℝ)-3)*derivative (unG D n)) := by
  rw [unG]
  simp [derivative_mul,add_comm]

def pairA (D n : ℕ) : Prop :=
  derivative (unG D (n+2)) =
    C (2*(n:ℝ)+(D:ℝ)-1)*unG D (n+1)+derivative (unG D n)
def pairB (D n : ℕ) : Prop :=
  X*derivative (unG D (n+1)) =
    C ((n:ℝ)+1)*unG D (n+1)+derivative (unG D n)

lemma derive_A (D n : ℕ) (hB : pairB D n) : pairA D n := by
  unfold pairA pairB at *
  rw [derivative_unG_recurrence,hB]
  have h : C (2*(n:ℝ)+(D:ℝ)-1) *
      (unG D (n+1)+(C ((n:ℝ)+1)*unG D (n+1)+derivative (unG D n))) -
      C ((n:ℝ)+(D:ℝ)-3)*derivative (unG D n) =
      C ((n:ℝ)+2)*(C (2*(n:ℝ)+(D:ℝ)-1)*unG D (n+1)+derivative (unG D n)) := by
    simp only [map_add,map_sub,map_mul,map_natCast,C_1,map_ofNat]
    ring
  rw [h,←mul_assoc,←C_mul]
  have h0 : ((n:ℝ)+2) ≠ 0 := by positivity
  rw [one_div_mul_cancel h0,C_1,one_mul]

lemma unG_recur_scaled (D n : ℕ) :
    C ((n:ℝ)+2)*unG D (n+2) =
      C (2*(n:ℝ)+(D:ℝ)-1)*(X*unG D (n+1))-
        C ((n:ℝ)+(D:ℝ)-3)*unG D n := by
  rw [unG,←mul_assoc,←C_mul]
  have h0 : ((n:ℝ)+2) ≠ 0 := by positivity
  rw [mul_one_div_cancel h0,C_1,one_mul]

lemma derive_B (D n : ℕ) (ha0 : pairA D n) (ha1 : pairA D (n+1)) (hb0 : pairB D n) :
    pairB D (n+2) := by
  unfold pairA pairB at *
  push_cast at ha1 ⊢
  have hrec := unG_recur_scaled D (n+1)
  push_cast at hrec
  calc
    _ = C (2*((n:ℝ)+1)+(D:ℝ)-1)*(X*unG D (n+1+1))+
        X*derivative (unG D (n+1)) := by rw [show n+2+1=n+1+2 by omega,ha1]; ring
    _ = C (2*((n:ℝ)+1)+(D:ℝ)-1)*(X*unG D (n+1+1))+
        (C ((n:ℝ)+1)*unG D (n+1)+derivative (unG D n)) := by rw [hb0]
    _ = C ((n:ℝ)+1+2)*unG D (n+1+2)+
        (C (2*(n:ℝ)+(D:ℝ)-1)*unG D (n+1)+derivative (unG D n)) := by
      rw [hrec]
      simp only [map_add,map_sub,map_mul,map_natCast,C_1,map_ofNat]
      ring
    _ = _ := by rw [←ha0,show n+1+2=n+2+1 by omega]; ring_nf

theorem derivative_pairs (D n : ℕ) : pairA D n ∧ pairB D n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hB : pairB D 0 := by simp [pairB,unG,derivative_mul,mul_comm]
    exact ⟨derive_A D 0 hB,hB⟩
  | one =>
    have hb0 : pairB D 0 := by simp [pairB,unG,derivative_mul,mul_comm]
    have ha0 := derive_A D 0 hb0
    have hb1 : pairB D 1 := by
      unfold pairB pairA at *
      norm_num at ha0 ⊢
      rw [ha0]
      have hr := unG_recur_scaled D 0
      norm_num at hr
      rw [hr]
      simp [unG,derivative_mul]
      ring
    exact ⟨derive_A D 1 hb1,hb1⟩
  | more n ih0 ih1 =>
    have hB := derive_B D n ih0.1 ih1.1 ih0.2
    exact ⟨derive_A D (n+2) hB,hB⟩

#print axioms eval_unG
#print axioms derivative_pairs

end
end VenezianoEndpoints
