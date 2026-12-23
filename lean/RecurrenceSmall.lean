import RecurrenceUniform

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem recurrence_uniform_small (L l : ℕ) (h : ℕ → ℝ) (hL : L≤2)
    (hN : 6≤l+2*L+1) (hrec : recurrenceHyp L l h) :
    Ssum L h≤64*((l:ℝ)+2*(L:ℝ)+1)*h L := by
  interval_cases L
  · simp [Ssum,hrec.1]
    positivity
  · have hl : 3≤l := by omega
    have hlr : (3:ℝ)≤l := by exact_mod_cast hl
    have h1 := hrec.2 1 (by decide) (by decide)
    norm_num [sum_range_succ,hrec.1] at h1
    have hS : Ssum 1 h=1 := by norm_num [Ssum,sum_range_succ,vCoeff,hrec.1,Nat.factorial]
    rw [h1,hS]
    let a:ℝ:=(l:ℝ)-3
    have ha : 0≤a := by dsimp[a]; linarith
    unfold recC vCoeff recurrenceD recurrenceDen
    norm_num [Nat.factorial]
    rw [show (l:ℝ)=a+3 by dsimp[a]; ring]
    have he : 64*(a+3+2+1)*
        ((a+3)*(a+3+3)/(6*(2*(a+3)+9)))-1 =
      (32*a^3+480*a^2+2298*a+3411)/(6*a+45) := by field_simp; ring
    have hp : 0≤(32*a^3+480*a^2+2298*a+3411)/(6*a+45) := by positivity
    -- Both sides of the source comparison are normalized explicitly.
    apply sub_nonneg.mp
    calc
      0 ≤ (32*a^3+480*a^2+2298*a+3411)/(6*a+45) := hp
      _ = _ := by field_simp; ring
  · have hl : 1≤l := by omega
    have hlr : (1:ℝ)≤l := by exact_mod_cast hl
    have h1 := hrec.2 1 (by decide) (by decide)
    have h2 := hrec.2 2 (by decide) (by decide)
    norm_num [sum_range_succ,hrec.1] at h1 h2
    have hS : Ssum 2 h=h 1+1/3 := by
      norm_num [Ssum,sum_range_succ,vCoeff,hrec.1,Nat.factorial]
    rw [h2,hS,h1]
    let a:ℝ:=(l:ℝ)-1
    have ha : 0≤a := by dsimp[a]; linarith
    unfold recC vCoeff recurrenceD recurrenceDen
    norm_num [Nat.factorial]
    rw [show (l:ℝ)=a+1 by dsimp[a]; ring]
    have hp : 0≤(80*a^5+2048*a^4+20242*a^3+94591*a^2+200013*a+134976)/(90*(2*a+11)*(2*a+13)) := by positivity
    apply sub_nonneg.mp
    calc
      0 ≤ (80*a^5+2048*a^4+20242*a^3+94591*a^2+200013*a+134976)/(90*(2*a+11)*(2*a+13)) := hp
      _ = _ := by field_simp; ring

theorem recurrence_uniform (L l : ℕ) (h : ℕ → ℝ) (hN : 6≤l+2*L+1)
    (hrec : recurrenceHyp L l h) :
    Ssum L h≤64*((l:ℝ)+2*(L:ℝ)+1)*h L := by
  by_cases hL : L≤2
  · exact recurrence_uniform_small L l h hL hN hrec
  · exact recurrence_uniform_large L l h (by omega) hrec

#print axioms recurrence_uniform
end
end VenezianoEndpoints
