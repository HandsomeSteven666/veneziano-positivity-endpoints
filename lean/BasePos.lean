import Difference

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Only ordinary Veneziano residues at the highest allowed dimension,
a positivity theorem separately used in WWZ. -/
def baseVenezianoInput : Prop := ∀ N : ℕ, 6≤N → posN 10 N (residueAngular N 0)

theorem posN_actual_coeff (D N γ : ℕ) (hD : 4≤D)
    (hpos : posN D N (residueAngular N γ)) (l : ℕ) : 0≤realCoeffs D γ N l := by
  by_cases hl : l<N
  · obtain ⟨a,ha,hea⟩ := hpos
    have hnid : N-1+1=N := by omega
    have heq : ∀ x ∈ Set.Icc (-1:ℝ) 1, (∑ j ∈ range (N-1+1), a j*gegen D j x) =
      ∑ j ∈ range (N-1+1), realCoeffs D γ N j*gegen D j x := by
      intro x hx
      rw [hnid,←hea x,angular_is_physical]
      exact exactResidueExpansion_full D N γ hD x
    have h := expansion_unique D (N-1) hD a _ heq l (by omega)
    rw [←h]
    exact ha l hl
  · unfold realCoeffs
    rw [coeff_degree_zero D γ N l (by omega)]
    norm_num

theorem small_positive (D γ N l : ℕ) (hD : validDim D) (hg : γ≤2)
    (hN : N<6) : 0≤realCoeffs D γ N l := by
  by_cases hl : l<N
  · have hl5 : l≤5 := by omega
    obtain ⟨h4,h10⟩ := hD
    have hn5 : N≤5 := by omega
    have h : (0:ℚ)≤coeffQ D γ N l := by
      interval_cases D <;> interval_cases γ <;> interval_cases N <;> interval_cases l <;> decide +kernel
    unfold realCoeffs
    exact_mod_cast h
  · unfold realCoeffs
    rw [coeff_degree_zero D γ N l (by omega)]
    norm_num

theorem source_base_positive (D : ℕ) (hD : validDim D)
    (hbase : baseVenezianoInput) (hpres : deltaPreservesInput) (hconn : connectionInput) :
    BasePositive (realCoeffs D) := by
  intro γ N l hg
  by_cases hN : N<6
  · exact small_positive D γ N l hD hg hN
  have hN' : 6≤N := by omega
  have hn : (6:ℝ)≤N := by exact_mod_cast hN'
  have h0 := hbase N hN'
  have hδ := hpres N hN' _ h0
  have hδ2 := hpres N hN' _ hδ
  let c : ℝ := ((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1)
  have hc : 0<c := by dsimp [c]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h1 : posN 10 N (residueAngular N 1) := by
    have h := pos_scale hδ (show 0≤1/c by positivity)
    convert h using 1
    funext x
    rw [delta_residue N 0 (by omega)]
    norm_num
    change residueAngular N 1 x=c⁻¹*(c*residueAngular N 1 x)
    rw [←mul_assoc,inv_mul_cancel₀ (ne_of_gt hc),one_mul]
  have hK : 0<deltaFactor N := by
    unfold deltaFactor
    exact mul_pos (mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by linarith)) (by linarith)
  have h2 : posN 10 N (residueAngular N 2) := by
    have h := pos_scale hδ2 (show 0≤1/deltaFactor N by positivity)
    convert h using 1
    funext x
    rw [double_delta_identity N hN' x]
    field_simp [ne_of_gt hK]
  have hpos : posN 10 N (residueAngular N γ) := by
    interval_cases γ <;> assumption
  exact posN_actual_coeff D N γ hD.1 (hconn D N hD _ hpos) l

#print axioms source_base_positive
end
end VenezianoEndpoints
