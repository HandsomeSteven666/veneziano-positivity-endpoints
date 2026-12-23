import PowerSeriesPolynomial
import Mathlib.Algebra.Polynomial.BigOperators
open scoped BigOperators Polynomial PowerSeries
open Finset Polynomial
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def prodPoly (d:ℕ) : ℚ[X] :=
  ∏ j∈range d, (X-C (2*(j:ℚ)+1-(d:ℚ)))

lemma prodPoly_monic (d:ℕ) : (prodPoly d).Monic ∧ (prodPoly d).natDegree=d := by
  unfold prodPoly
  have hm : ∀ j∈range d, (X-C (2*(j:ℚ)+1-(d:ℚ))).Monic := fun j _ => monic_X_sub_C _
  constructor
  · exact monic_prod_of_monic _ _ hm
  · rw [natDegree_prod_of_monic _ _ hm]
    simp only [natDegree_X_sub_C,sum_const,card_range,nsmul_eq_mul,mul_one]
    rfl

theorem genPoly_identity (d:ℕ) : genPoly d=prodPoly d := by
  cases d with
  | zero =>
    simp [genPoly,prodPoly,G_const]
  | succ d =>
    have hg:=genPoly_monic (d+1)
    have hp:=prodPoly_monic (d+1)
    let q := genPoly (d+1)-prodPoly (d+1)
    have hdeg : q.natDegree < d+1 := by
      have hle:q.natDegree≤d+1 := by
        change (genPoly (d+1)-prodPoly (d+1)).natDegree≤d+1
        exact (natDegree_sub_le _ _).trans (by simp [hg.2,hp.2])
      have hc : q.coeff (d+1)=0 := by
        change (genPoly (d+1)-prodPoly (d+1)).coeff (d+1)=0
        rw [coeff_sub]
        have hgc : (genPoly (d+1)).coeff (d+1)=1 := by
          calc
            _ = (genPoly (d+1)).leadingCoeff := by rw [leadingCoeff,hg.2]
            _ = 1 := hg.1
        have hpc : (prodPoly (d+1)).coeff (d+1)=1 := by
          calc
            _ = (prodPoly (d+1)).leadingCoeff := by rw [leadingCoeff,hp.2]
            _ = 1 := hp.1
        rw [hgc,hpc,sub_self]
      by_contra h
      have hEq : q.natDegree=d+1 := le_antisymm hle (Nat.le_of_not_gt h)
      have hq : q ≠ 0 := by
        intro hz
        simp [hz] at hEq
      exact (leadingCoeff_ne_zero.mpr hq) (by rw [leadingCoeff,hEq,hc])
    have hinj : Function.Injective (fun j:Fin (d+1) => (2*((j:ℕ):ℚ)+1-((d+1:ℕ):ℚ))) := by
      intro i j h
      dsimp at h
      apply Fin.ext
      exact_mod_cast (show ((i:ℕ):ℚ)=((j:ℕ):ℚ) by linarith)
    have heval : ∀ j:Fin (d+1),q.eval (2*((j:ℕ):ℚ)+1-((d+1:ℕ):ℚ))=0 := by
      intro j
      change (genPoly (d+1)-prodPoly (d+1)).eval _ = 0
      rw [eval_sub,genPoly_eval,G_root (d+1) j j.isLt,mul_zero]
      unfold prodPoly
      rw [eval_prod]
      have hz := prod_eq_zero (mem_range.mpr j.isLt) (f:=fun i:ℕ => eval (2*((j:ℕ):ℚ)+1-((d+1:ℕ):ℚ)) (X-C (2*(i:ℚ)+1-((d+1:ℕ):ℚ))))
        (by simp)
      rw [hz,sub_zero]
    exact sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj heval (by simpa using hdeg))

#print axioms genPoly_identity
end
end VenezianoEndpoints.PS
