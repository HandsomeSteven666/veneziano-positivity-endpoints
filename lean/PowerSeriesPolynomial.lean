import PowerSeriesRoots
import Mathlib.Algebra.Polynomial.Roots
open scoped PowerSeries BigOperators Polynomial
open Finset
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def G (N:ℕ) : F := PowerSeries.C ℚ ((2:ℚ)^N)*T⁻¹^N*E N

lemma G_const (N:ℕ) : PowerSeries.coeff ℚ 0 (G N)=1 := by
  have hE : PowerSeries.constantCoeff ℚ (E N)=1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_E]; norm_num
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,G]
  simp only [map_mul,map_pow,PowerSeries.constantCoeff_inv,T_const,hE,PowerSeries.constantCoeff_C]
  simp

theorem G_root (d j:ℕ) (hj:j<d) :
    PowerSeries.coeff ℚ d (G (d+1)*E (2*(j:ℚ)+1-(d:ℚ)))=0 := by
  unfold G
  rw [mul_assoc _ (E _) (E _),E_mul]
  have he : ((d+1:ℕ):ℚ)+(2*(j:ℚ)+1-(d:ℚ))=((j+1:ℕ):ℚ)*2 := by push_cast;ring
  rw [he,←E_pow,mul_assoc,PowerSeries.coeff_C_mul]
  rw [mul_comm (T⁻¹^ (d+1)) (E 2^(j+1)),root_band (j+1) d (by omega) (by omega),mul_zero]

def genPoly (d:ℕ) : ℚ[X] :=
   ∑ j∈range (d+1), Polynomial.C ((Nat.factorial d:ℚ)*PowerSeries.coeff ℚ (d-j) (G (d+1))/(Nat.factorial j:ℚ))*Polynomial.X^j

theorem genPoly_eval (d:ℕ) (y:ℚ) : (genPoly d).eval y =
    (Nat.factorial d:ℚ)*PowerSeries.coeff ℚ d (G (d+1)*E y) := by
  rw [genPoly,mul_comm (G (d+1)) (E y),PowerSeries.coeff_mul]
  -- convolution indices put the exponential coefficient first
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [coeff_E]
  ring

theorem genPoly_coeff (d j:ℕ) : (genPoly d).coeff j =
    if j≤d then (Nat.factorial d:ℚ)*PowerSeries.coeff ℚ (d-j) (G (d+1))/(Nat.factorial j:ℚ) else 0 := by
  rw [genPoly,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h:j≤d
  · rw [if_pos h,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp
    · intro b hb hne
      simp [hne,Ne.symm hne]
  · rw [if_neg h]
    apply sum_eq_zero
    intro b hb
    have hne:j≠b := by
      intro hh
      subst b
      exact h (Nat.lt_succ_iff.mp (mem_range.mp hb))
    simp [hne,Ne.symm hne]

theorem genPoly_monic (d:ℕ) : (genPoly d).Monic ∧ (genPoly d).natDegree=d := by
  have hc : (genPoly d).coeff d=1 := by
    rw [genPoly_coeff,if_pos le_rfl,Nat.sub_self,G_const,mul_one,div_self]
    exact_mod_cast Nat.factorial_ne_zero d
  have hd : (genPoly d).natDegree≤d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [genPoly_coeff,if_neg (not_le_of_gt hj)]
  have hd' : d≤(genPoly d).natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc];norm_num)
  have hh:=le_antisymm hd hd'
  refine ⟨?_,hh⟩
  unfold Polynomial.Monic Polynomial.leadingCoeff
  rw [hh,hc]

#print axioms G_root
#print axioms genPoly_eval
#print axioms genPoly_monic
end
end VenezianoEndpoints.PS
