import Constants
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators Topology
open Finset Filter
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def invPow (q K n : ℕ) : ℝ := 1/((K+n:ℕ):ℝ)^q

lemma invPow_nonneg (q K n : ℕ) : 0 ≤ invPow q K n := by unfold invPow; positivity

lemma invPow_decreasing (q K n : ℕ) (hK : 1≤K) :
    invPow q K (n+1) ≤ invPow q K n := by
  unfold invPow
  apply one_div_le_one_div_of_le (by positivity)
  gcongr <;> omega

lemma telescoping_sum (q K m : ℕ) :
    (∑ n ∈ range m, (invPow q K n-invPow q K (n+1))) =
      invPow q K 0-invPow q K m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    ring

lemma invPow_tends_zero (q K : ℕ) (hq : 1≤q) :
    Tendsto (invPow q K) atTop (𝓝 0) := by
  have hc : Tendsto (fun n:ℕ => ((K+n:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast Nat.le_add_left n K) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n:ℕ => ((K+n:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc
  have h := hi.pow q
  have hq0 : q≠0 := by omega
  rw [zero_pow hq0] at h
  change Tendsto (fun n:ℕ => 1/((K+n:ℕ):ℝ)^q) atTop (𝓝 0)
  simpa only [one_div,inv_pow] using h

theorem telescope_hasSum (q K : ℕ) (hq : 1≤q) (hK : 1≤K) :
    HasSum (fun n => invPow q K n-invPow q K (n+1)) (invPow q K 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => sub_nonneg.mpr (invPow_decreasing q K n hK)) _).2
  simp_rw [telescoping_sum]
  simpa using tendsto_const_nhds.sub (invPow_tends_zero q K hq)

def zetaVal (p : ℕ) : ℝ := ∑' n:ℕ, invPow p 1 n

lemma tail_term_two_hi (K n : ℕ) (hK : 1≤K) :
    invPow 2 (K+1) n ≤ invPow 1 K n-invPow 1 K (n+1) := by
  let t : ℝ := ((K+n:ℕ):ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t+1≠0 := by linarith
  have ht0 := ne_of_gt ht
  unfold invPow
  push_cast
  change (1:ℝ)/((K:ℝ)+1+(n:ℝ))^2 ≤ 1/((K:ℝ)+(n:ℝ))^1-1/((K:ℝ)+((n:ℝ)+1))^1
  have e1 : (K:ℝ)+1+n=t+1 := by dsimp [t]; push_cast; ring
  have e2 : (K:ℝ)+(n+1:ℝ)=t+1 := by dsimp [t]; push_cast; ring
  have e3 : (K:ℝ)+n=t := by dsimp [t]; push_cast; rfl
  rw [e1,e2,e3]
  have e : (1:ℝ)/t^1-1/(t+1)^1 = 1/(t*(t+1)) := by field_simp <;> ring
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma tail_term_two_lo (K n : ℕ) (hK : 1≤K) :
    invPow 1 (K+1) n-invPow 1 (K+1) (n+1) ≤ invPow 2 (K+1) n := by
  let t : ℝ := ((K+1+n:ℕ):ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t+1≠0 := by linarith
  have ht0 := ne_of_gt ht
  unfold invPow
  have e : ((K+1+(n+1):ℕ):ℝ)=t+1 := by dsimp [t]; push_cast; ring
  rw [e]
  change 1/t^1-1/(t+1)^1 ≤ 1/t^2
  have e : (1:ℝ)/t^1-1/(t+1)^1 = 1/(t*(t+1)) := by field_simp <;> ring
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma tail_term_three_hi (K n : ℕ) (hK : 1≤K) :
    invPow 3 (K+1) n ≤ (1/2)*(invPow 2 K n-invPow 2 K (n+1)) := by
  let t : ℝ := ((K+n:ℕ):ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t+1≠0 := by linarith
  have ht0 := ne_of_gt ht
  unfold invPow
  have e1 : ((K+1+n:ℕ):ℝ)=t+1 := by dsimp [t]; push_cast; ring
  have e2 : ((K+(n+1):ℕ):ℝ)=t+1 := by dsimp [t]; push_cast; ring
  rw [e1,e2]
  change 1/(t+1)^3 ≤ (1/2)*(1/t^2-1/(t+1)^2)
  have e : (1/2:ℝ)*(1/t^2-1/(t+1)^2) = (2*t+1)/(2*t^2*(t+1)^2) := by field_simp; ring
  rw [e]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sq_nonneg (t+1)) (show 0≤3*t+1 by linarith)]

lemma tail_term_four_hi (K n : ℕ) (hK : 1≤K) :
    invPow 4 (K+1) n ≤ (1/3)*(invPow 3 K n-invPow 3 K (n+1)) := by
  let t : ℝ := ((K+n:ℕ):ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t+1≠0 := by linarith
  have ht0 := ne_of_gt ht
  unfold invPow
  have e1 : ((K+1+n:ℕ):ℝ)=t+1 := by dsimp [t]; push_cast; ring
  have e2 : ((K+(n+1):ℕ):ℝ)=t+1 := by dsimp [t]; push_cast; ring
  rw [e1,e2]
  change 1/(t+1)^4 ≤ (1/3)*(1/t^3-1/(t+1)^3)
  have e : (1/3:ℝ)*(1/t^3-1/(t+1)^3) = (3*t^2+3*t+1)/(3*t^3*(t+1)^3) := by field_simp; ring
  rw [e]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (pow_nonneg (show 0≤t+1 by linarith) 3) (show 0≤6*t^2+4*t+1 by nlinarith)]

theorem tail_two (K : ℕ) (hK : 1≤K) :
    Summable (invPow 2 (K+1)) ∧
      1/((K+1:ℕ):ℝ) ≤ ∑' n, invPow 2 (K+1) n ∧
      (∑' n, invPow 2 (K+1) n) ≤ 1/(K:ℝ) := by
  have htel := telescope_hasSum 1 K (by omega) hK
  have htello := telescope_hasSum 1 (K+1) (by omega) (by omega)
  have hs := Summable.of_nonneg_of_le (invPow_nonneg 2 (K+1))
    (fun n => tail_term_two_hi K n hK) htel.summable
  refine ⟨hs,?_,?_⟩
  · have h := htello.summable.tsum_le_tsum (fun n => tail_term_two_lo K n hK) hs
    rw [htello.tsum_eq] at h
    simpa [invPow] using h
  · have h := hs.tsum_le_tsum (fun n => tail_term_two_hi K n hK) htel.summable
    rw [htel.tsum_eq] at h
    simpa [invPow] using h

theorem tail_three (K : ℕ) (hK : 1≤K) :
    Summable (invPow 3 (K+1)) ∧
      (∑' n, invPow 3 (K+1) n) ≤ 1/(2*(K:ℝ)^2) := by
  have htel := (telescope_hasSum 2 K (by omega) hK).mul_left (1/2:ℝ)
  have hs := Summable.of_nonneg_of_le (invPow_nonneg 3 (K+1))
    (fun n => tail_term_three_hi K n hK) htel.summable
  refine ⟨hs,?_⟩
  have h := hs.tsum_le_tsum (fun n => tail_term_three_hi K n hK) htel.summable
  rw [htel.tsum_eq] at h
  simpa [invPow,one_div,mul_inv,mul_comm] using h

theorem tail_four (K : ℕ) (hK : 1≤K) :
    Summable (invPow 4 (K+1)) ∧
      (∑' n, invPow 4 (K+1) n) ≤ 1/(3*(K:ℝ)^3) := by
  have htel := (telescope_hasSum 3 K (by omega) hK).mul_left (1/3:ℝ)
  have hs := Summable.of_nonneg_of_le (invPow_nonneg 4 (K+1))
    (fun n => tail_term_four_hi K n hK) htel.summable
  refine ⟨hs,?_⟩
  have h := hs.tsum_le_tsum (fun n => tail_term_four_hi K n hK) htel.summable
  rw [htel.tsum_eq] at h
  simpa [invPow,one_div,mul_inv,mul_comm] using h

#print axioms tail_two
#print axioms tail_three
#print axioms tail_four
end
end VenezianoEndpoints
