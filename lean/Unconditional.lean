import BesselRecurrence
import OneInput

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def physicalPref (N γ l:ℕ) : ℝ :=
  projPref N (N-2*γ-1) l/((2:ℝ)^(N-2*γ-1)*(Nat.factorial (N+γ):ℝ))

lemma pref_positive (N γ l:ℕ) (hN:1≤N) : 0<physicalPref N γ l := by
  unfold physicalPref projPref
  have hv:0<nu 10 := by norm_num [nu]
  have hr:=rising_pos _ hv l
  have hK:=normK_pos 10 l (by decide)
  have hNr : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  positivity

lemma pref_ratio (N l:ℕ) (hN:3≤N) :
    (((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1))*physicalPref N 1 l=4*physicalPref N 0 l := by
  obtain ⟨m,hm⟩ : ∃ m:ℕ,N=m+3 := ⟨N-3,by omega⟩
  subst N
  unfold physicalPref projPref
  simp only [Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.add_zero]
  rw [show m+3-2-1=m by omega,show m+3-1=m+2 by omega,
      show m+3+1=m+2+1+1 by omega,show m+3=m+2+1 by omega]
  rw [Nat.factorial_succ (m+2+1),Nat.factorial_succ (m+2),Nat.factorial_succ (m+1),Nat.factorial_succ m,pow_add]
  push_cast
  have hf : (Nat.factorial m:ℝ)≠0 := by positivity
  have h1 : (m:ℝ)+1≠0 := by positivity
  have h2 : (m:ℝ)+1+1≠0 := by positivity
  have h3 : (m:ℝ)+2+1≠0 := by positivity
  have h4 : (m:ℝ)+2+1+1≠0 := by positivity
  have hv:0<nu 10 := by norm_num [nu]
  have hr:=ne_of_gt (rising_pos _ hv l)
  field_simp [hf,h1,h2,h3,h4,hr,show (2:ℝ)^l≠0 by positivity,show (2:ℝ)^m≠0 by positivity]
  ring

/-- The final formerly external source input, WWZ Eqs.37–41, is
now a proved theorem of Lean about the actual residual coefficients. -/
theorem exact_source_representation : recurrenceRepresentationInput := by
  intro N l hN hl hp
  let L:ℕ:=(N-l-1)/2
  have hNL:N=l+2*L+1 := by dsimp[L];omega
  refine ⟨PS.hSeq N l,physicalPref N 0 l,pref_positive N 0 l (by omega),PS.h_recurrence N l L (by omega) hNL,?_,?_⟩
  · have he:=PS.actual_H N 0 l L (by omega) (by omega)
    simpa [physicalPref,PS.hSeq,PS.H] using he
  · by_cases hL:L=0
    · have hzero : realCoeffs 10 1 N l=0 := by
        unfold realCoeffs
        rw [coeff_degree_zero 10 1 N l (by omega)]
        norm_num
      change (((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1))*realCoeffs 10 1 N l=4*physicalPref N 0 l*Ssum L (PS.hSeq N l)
      rw [hzero,hL]
      simp [Ssum]
    · have hf := PS.actual_H N 1 l (L-1) (by omega) (by omega)
      change realCoeffs 10 1 N l=physicalPref N 1 l*(PowerSeries.coeff ℚ (2*(L-1)) (PS.G (N-2)*PS.Phi N l):ℝ) at hf
      rw [PS.H_delta_conv N l L (by omega) (by omega)] at hf
      rw [hf,←mul_assoc,pref_ratio N l (by omega),mul_assoc]

theorem WWZ_eq35 : eq35Input := eq35_from_representation exact_source_representation

/-- Exact sharp attained endpoint in each dimension, with only the
physical parameter/domain restrictions of the original statement. -/
theorem endpoint_typeI (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε)
    (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤1/bRatio D :=
  endpoint_typeI_one_input exact_source_representation D hD ε he hdefined

theorem endpoint_typeII (D : ℕ) (hD : validDim D) (ε : ℝ) (he : 0≤ε) :
    (∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
      ε≤1/(kappaZ+bRatio D-lambdaZ*aRatio D) :=
  endpoint_typeII_one_input exact_source_representation D hD ε he

theorem endpoint_commonI (ε : ℝ) (he : 0≤ε) (hdefined : 1-ε*W2Z/W0Z ≠ 0) :
    (∀ D, validDim D → ∀ N l, 0≤typeI (realCoeffs D) W0Z W2Z ε N l) ↔ ε≤14/33 :=
  endpoint_commonI_one_input exact_source_representation ε he hdefined

theorem endpoint_commonII (ε : ℝ) (he : 0≤ε) :
    (∀ D, validDim D → ∀ N l, 0≤typeII (realCoeffs D) lambdaZ kappaZ ε N l) ↔
      ε≤1/(kappaZ+33/14-(22/3)*lambdaZ) :=
  endpoint_commonII_one_input exact_source_representation ε he

#print axioms exact_source_representation
#print axioms WWZ_eq35
#print axioms endpoint_typeI
#print axioms endpoint_typeII
#print axioms endpoint_commonI
#print axioms endpoint_commonII
end
end VenezianoEndpoints
