import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

open scoped PowerSeries
open PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

abbrev F := PowerSeries ℚ

def E (a : ℚ) : F := PowerSeries.rescale a (PowerSeries.exp ℚ)
def T : F := PowerSeries.mk (fun n => (2:ℚ)^(n+1)/(Nat.factorial (n+1):ℚ))
abbrev der : F → F := PowerSeries.derivativeFun

theorem coeff_E (a : ℚ) (n : ℕ) :
    PowerSeries.coeff ℚ n (E a)=a^n/(Nat.factorial n:ℚ) := by
  rw [E,PowerSeries.coeff_rescale,PowerSeries.coeff_exp]
  simp
  ring

theorem E_mul (a b : ℚ) : E a*E b=E (a+b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

theorem E_zero : E 0=1 := by
  ext n
  rw [coeff_E,PowerSeries.coeff_one]
  cases n <;> simp

theorem E_pow (a : ℚ) (n : ℕ) : E a^n=E ((n:ℚ)*a) := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [pow_succ,ih,E_mul]
    push_cast <;> try rfl
    ring_nf

theorem der_E (a : ℚ) : der (E a)=PowerSeries.C ℚ a*E a := by
  ext n
  rw [PowerSeries.coeff_derivativeFun,PowerSeries.coeff_C_mul,coeff_E,coeff_E,pow_succ,Nat.factorial_succ]
  push_cast
  have h1 : ((n:ℚ)+1)≠0 := by positivity
  have hf : (Nat.factorial n:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h1,hf]
  ring

theorem T_const : PowerSeries.constantCoeff ℚ T=2 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [T,PowerSeries.coeff_mk,Nat.factorial]

theorem X_mul_T : (PowerSeries.X : F)*T=E 2-1 := by
  ext n
  cases n with
  | zero =>
    rw [map_sub,coeff_E,PowerSeries.coeff_one]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [show (PowerSeries.X : F)=(PowerSeries.X)^1 by simp,
      PowerSeries.coeff_X_pow_mul, map_sub,coeff_E]
    simp [T,PowerSeries.coeff_mk,PowerSeries.coeff_one]

lemma der_mul (a b:F) : der (a*b) = a*der b+b*der a := by
  simpa only [smul_eq_mul] using PowerSeries.derivativeFun_mul (f:=a) (g:=b)

theorem T_der : T+(PowerSeries.X : F)*der T=PowerSeries.C ℚ 2*E 2 := by
  have h := congrArg der X_mul_T
  change der ((PowerSeries.X:F)*T)=der (E 2-1) at h
  -- derivativeFun is the underlying linear derivation.
  have hdX : der (PowerSeries.X:F)=1 := PowerSeries.derivative_X
  rw [der_mul,hdX] at h
  simp only [mul_one,one_mul] at h
  have he : der (E 2-1)=der (E 2) := by
    change (PowerSeries.derivative ℚ) (E 2-1)=(PowerSeries.derivative ℚ) (E 2)
    rw [map_sub]
    change der (E 2)-der (1:F)=der (E 2)
    rw [show der (1:F)=0 from PowerSeries.derivativeFun_one,sub_zero]
  rw [he,der_E] at h
  simpa [add_comm] using h

lemma der_inv_pow (d : ℕ) :
    der (T⁻¹^d) = -PowerSeries.C ℚ (d:ℚ)*T⁻¹^(d+1)*der T := by
  induction d with
  | zero => simp [PowerSeries.derivativeFun_one]
  | succ d ih =>
    rw [pow_succ (T⁻¹) d,der_mul,ih]
    have hinv : der T⁻¹ = -T⁻¹^2*der T := PowerSeries.derivative_inv' T
    rw [hinv]
    push_cast <;> try rfl
    rw [map_add,map_one,pow_succ T⁻¹ (d+1),pow_succ T⁻¹ d]
    ring

/-- Formal residue vanishing, without analytic contour integration. -/
theorem root_coefficient_zero (d : ℕ) (hd : 0<d) :
    PowerSeries.coeff ℚ d (E 2*T⁻¹^(d+1))=0 := by
  have hT : PowerSeries.constantCoeff ℚ T≠0 := by rw [T_const]; norm_num
  have hInv : T*T⁻¹=1 := PowerSeries.mul_inv_cancel T hT
  have hcancel : T*T⁻¹^(d+1)=T⁻¹^d := by
    rw [pow_succ]
    calc
      _ = (T*T⁻¹)*(T⁻¹^d) := by ring
      _ = _ := by rw [hInv,one_mul]
  have heq : (PowerSeries.X:F)*der (T⁻¹^d)-PowerSeries.C ℚ (d:ℚ)*T⁻¹^d =
      -PowerSeries.C ℚ (2*(d:ℚ))*(E 2*T⁻¹^(d+1)) := by
    rw [der_inv_pow,show PowerSeries.C ℚ (2*(d:ℚ))=PowerSeries.C ℚ (d:ℚ)*PowerSeries.C ℚ 2 by rw [map_mul,mul_comm]]
    calc
      _ = -(PowerSeries.C ℚ (d:ℚ))*(T⁻¹^(d+1))*(T+PowerSeries.X*der T) := by
        rw [←hcancel]
        ring
      _ = _ := by rw [T_der]; ring
  have h := congrArg (PowerSeries.coeff ℚ d) heq
  have hX : PowerSeries.coeff ℚ d ((PowerSeries.X:F)*der (T⁻¹^d)) =
      PowerSeries.coeff ℚ d (T⁻¹^d)*(d:ℚ) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:d≠0)
    rw [show (PowerSeries.X:F)=(PowerSeries.X)^1 by simp,
      show m.succ=m+1 by rfl,PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_derivativeFun]
    push_cast <;> try rfl
  simp only [map_sub,hX,PowerSeries.coeff_C_mul,map_neg,neg_mul] at h
  have h0 : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hh : (d:ℚ)*PowerSeries.coeff ℚ d (E 2*T⁻¹^(d+1))=0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_left h0

#print axioms root_coefficient_zero
end
end VenezianoEndpoints.PS
