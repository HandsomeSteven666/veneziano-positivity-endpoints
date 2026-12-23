import RecurrenceCoeff
import UniformAlgebra

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

/-- Exact coefficient recurrence (WWZ 39/77), indexed by j=r-2. -/
def recurrenceHyp (L l : ℕ) (h : ℕ → ℝ) : Prop :=
  h 0=1 ∧ ∀ p, 1≤p → p≤L →
    h p = ∑ j∈range p, recC L l p (j+2)*h (p-1-j)

def Ssum (L : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range L, vCoeff (j+1)*h (L-1-j)

theorem h_pre_positive (L l : ℕ) (h : ℕ → ℝ) (hL : 3≤L) (hrec : recurrenceHyp L l h) :
    ∀ p, p≤L-1 → 0<h p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hp0 : p=0
    · rw [hp0,hrec.1]; norm_num
    rw [hrec.2 p (by omega) (by omega)]
    apply sum_pos
    · intro j hj
      have hj' := mem_range.mp hj
      exact mul_pos (recC_pre_pos L l p (j+2) (by omega) (by omega) (by omega) hp)
        (ih (p-1-j) (by omega) (by omega))
    · exact ⟨0,mem_range.mpr (by omega)⟩

theorem recurrence_uniform_large (L l : ℕ) (h : ℕ → ℝ) (hL : 3≤L)
    (hrec : recurrenceHyp L l h) :
    Ssum L h ≤ 64*((l:ℝ)+2*(L:ℝ)+1)*h L := by
  let N:ℝ:=(l:ℝ)+2*(L:ℝ)+1
  let R:ℝ:=∑ j∈range (L-2), recC L l L (j+4)*h (L-3-j)
  let y:ℝ:=h (L-2)
  let q:ℝ:=∑ j∈range (L-2), recC L l (L-1) (j+3)*h (L-3-j)
  have hp := h_pre_positive L l h hL hrec
  have hy : 0≤y := (hp _ (by omega)).le
  have hterm (j : ℕ) (hj : j∈range (L-2)) : 0≤h (L-3-j) := (hp _ (by omega)).le
  have hR : 0≤R := sum_nonneg (fun j hj => mul_nonneg
    (recC_last_pos L l (j+4) (by omega) (by have h:=mem_range.mp hj; omega)).le (hterm j hj))
  have hq : 0≤q := sum_nonneg (fun j hj => mul_nonneg
    (recC_pre_pos L l (L-1) (j+3) (by omega) (by omega)
    (by have h:=mem_range.mp hj;omega) le_rfl).le (hterm j hj))
  have hY : y=∑ j∈range (L-2), recC L l (L-2) (j+2)*h (L-3-j) := by
    dsimp [y]
    rw [hrec.2 (L-2) (by omega) (by omega)]
    apply sum_congr rfl
    intro j hj
    rw [show L-2-1-j=L-3-j by omega]
  have hQ : h (L-1) = q+recC L l (L-1) 2*y := by
    rw [hrec.2 (L-1) (by omega) (by omega)]
    rw [show (L-1)=L-2+1 by omega] -- normalize range before splitting first term
    rw [sum_range_succ']
    -- Restore L-1 parameter, and identify the shifted sum.
    have hA : (∑ k ∈ range (L-2), recC L l (L-2+1) (k+1+2)*h (L-2+1-1-(k+1)))=q := by
      unfold q
      apply sum_congr rfl
      intro k hk
      rw [show L-2+1=L-1 by omega,show k+1+2=k+3 by omega,
        show L-1-1-(k+1)=L-3-k by omega]
    rw [hA]
    simp only [zero_add,tsub_zero]
    rw [show L-2+1=L-1 by omega,show L-1-1=L-2 by omega]
  have hHraw : h L = R+recC L l L 3*y+recC L l L 2*h (L-1) := by
    rw [hrec.2 L (by omega) le_rfl]
    conv_lhs => rw [show L=L-1+1 by omega]
    rw [sum_range_succ']
    conv_lhs => lhs; rw [show L-1 = L-2+1 by omega]
    rw [sum_range_succ']
    simp only [show L-2+1+1=L by omega,show L-1+1=L by omega]
    have hA : (∑ k ∈ range (L-2), recC L l L (k+1+1+2)*h (L-1-(k+1+1)))=R := by
      unfold R
      apply sum_congr rfl
      intro j hj
      rw [show j+1+1+2=j+4 by omega,
        show L-1-(j+1+1)=L-3-j by omega]
    rw [hA]
    simp only [zero_add,tsub_zero]
    change R+recC L l L 3*h (L-1-1)+recC L l L 2*h (L-1)=R+recC L l L 3*y+recC L l L 2*h (L-1)
    rw [show L-1-1=L-2 by omega]
  obtain ⟨eC1,eC2,eC3⟩ := exact_C1_C2_C3 L l hL
  have hH : h L=C1 L l*q+C3 L l*y+R := by
    rw [hHraw,hQ,←eC1,←eC3]
    ring
  have hqBound : q≤(3/2)*Real.sqrt (R*y) := by
    let f : ℕ→ℝ := fun j => recC L l L (j+4)*h (L-3-j)
    let g : ℕ→ℝ := fun j => recC L l (L-2) (j+2)*h (L-3-j)
    have hf (j : ℕ) (hj : j∈range (L-2)) : 0≤f j := by
      have hj' := mem_range.mp hj
      exact mul_nonneg (recC_last_pos L l (j+4) (by omega) (by omega)).le (hterm j hj)
    have hg (j : ℕ) (hj : j∈range (L-2)) : 0≤g j := by
      have hj' := mem_range.mp hj
      exact mul_nonneg (recC_pre_pos L l (L-2) (j+2) (by omega) (by omega)
        (by omega) (by omega)).le (hterm j hj)
    have hsum : q ≤ (3/2)*(∑ j∈range (L-2), Real.sqrt (f j)*Real.sqrt (g j)) := by
      unfold q
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hratio := recC_cauchy L l (j+3) (by omega) (by omega)
      have hjh := hterm j hj
      have hF : 0≤recC L l L (j+4) := (recC_last_pos L l (j+4) (by omega) (by omega)).le
      have hG : 0≤recC L l (L-2) (j+2) := (recC_pre_pos L l (L-2) (j+2)
        (by omega) (by omega) (by omega) (by omega)).le
      have e : Real.sqrt (f j)*Real.sqrt (g j) =
        Real.sqrt (recC L l L (j+4)*recC L l (L-2) (j+2))*h (L-3-j) := by
        dsimp [f,g]
        rw [Real.sqrt_mul hF,Real.sqrt_mul hG,Real.sqrt_mul hF]
        calc
          _ = Real.sqrt (recC L l L (j+4))*Real.sqrt (recC L l (L-2) (j+2))*
              (Real.sqrt (h (L-3-j))*Real.sqrt (h (L-3-j))) := by ring
          _ = _ := by rw [←sq,Real.sq_sqrt hjh]
      have h' := mul_le_mul_of_nonneg_right hratio.le hjh
      rw [show j+3+1=j+4 by omega,show j+3-1=j+2 by omega] at h'
      rw [e]
      linarith
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range (L-2))
      (fun j=>Real.sqrt (f j)) (fun j=>Real.sqrt (g j))
    have hfs : (∑ j∈range (L-2), (Real.sqrt (f j))^2)=R := by
      unfold R
      apply sum_congr rfl
      intro j hj
      exact Real.sq_sqrt (hf j hj)
    have hgs : (∑ j∈range (L-2), (Real.sqrt (g j))^2)=y := by
      rw [hY]
      apply sum_congr rfl
      intro j hj
      exact Real.sq_sqrt (hg j hj)
    rw [hfs,hgs,←Real.sqrt_mul hR] at hcs
    have hcs' : (∑ j∈range (L-2), Real.sqrt (f j)*Real.sqrt (g j)) ≤ Real.sqrt (R*y) := hcs
    exact hsum.trans (mul_le_mul_of_nonneg_left hcs' (by norm_num))
  have hSraw : Ssum L h = (∑ j ∈ range (L-2), vCoeff (j+3)*h (L-3-j)) +
      (1/3)*y+h (L-1) := by
    unfold Ssum
    conv_lhs => rw [show L=L-1+1 by omega]
    rw [sum_range_succ']
    conv_lhs => lhs; rw [show L-1=L-2+1 by omega]
    rw [sum_range_succ']
    have e : (∑ j∈range (L-2),vCoeff (j+1+1+1)*h (L-2+1+1-1-(j+1+1))) =
      ∑ j∈range (L-2),vCoeff (j+3)*h (L-3-j) := by
      apply sum_congr rfl
      intro j hj
      rw [show j+1+1+1=j+3 by omega,show L-2+1+1-1-(j+1+1)=L-3-j by omega]
    rw [e]
    norm_num [vCoeff,Nat.factorial]
    rfl
  have hTail : (∑ j∈range (L-2), vCoeff (j+3)*h (L-3-j))≤N*R := by
    unfold R
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have h := mul_le_mul_of_nonneg_right (recC_tail L l (j+3) (by omega) (by omega)) (hterm j hj)
    rw [show j+3+1=j+4 by omega] at h
    dsimp[N]
    nlinarith
  have hS : Ssum L h≤q+(1/3+C2 L l)*y+N*R := by
    rw [hSraw,hQ,eC2]
    calc
      _ = (∑ j∈range (L-2), vCoeff (j+3)*h (L-3-j))+(q+(1/3+C2 L l)*y) := by ring
      _ ≤ N*R+(q+(1/3+C2 L l)*y) := add_le_add_right hTail _
      _ = _ := by ring
  exact uniform_algebra L l N R y q (h L) (Ssum L h)
    (by exact_mod_cast hL) (by positivity) rfl hR hy hq hqBound hH hS

#print axioms recurrence_uniform_large
end
end VenezianoEndpoints
