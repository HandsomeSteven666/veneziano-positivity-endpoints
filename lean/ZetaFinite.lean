import ZetaBox

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def M : ℕ := 10000000000000000
def floorTerm (p n : ℕ) : ℕ := M/(n+1)^p
def floorSum (p K : ℕ) : ℕ := ((List.range K).map (floorTerm p)).sum

theorem floorSum2 : floorSum 2 20000=16448840680972078 := by decide +kernel
theorem floorSum3 : floorSum 3 10000=12020568981595982 := by decide +kernel
theorem floorSum4 : floorSum 4 1000=10823232333782564 := by decide +kernel

lemma floor_term_bounds (p n : ℕ) :
    (floorTerm p n:ℝ)/(M:ℝ) ≤ invPow p 1 n ∧
    invPow p 1 n ≤ ((floorTerm p n:ℝ)+1)/(M:ℝ) := by
  let d : ℕ := (n+1)^p
  have hd : 0<d := by dsimp [d]; positivity
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hM : 0<(M:ℝ) := by norm_num [M]
  have h1 : floorTerm p n*d ≤ M := Nat.div_mul_le_self M d
  have h2 : M < (floorTerm p n+1)*d := by
    have hh := Nat.lt_div_mul_add (a:=M) hd
    unfold floorTerm
    change M < (M/d+1)*d
    simpa [Nat.add_mul] using hh
  have e : invPow p 1 n = 1/(d:ℝ) := by
    unfold invPow
    dsimp [d]
    push_cast
    rw [add_comm]
  rw [e]
  constructor
  · apply (div_le_div_iff₀ hM hdR).2
    exact_mod_cast h1
  · apply (div_le_div_iff₀ hdR hM).2
    exact_mod_cast h2.le

lemma floorSum_eq (p K : ℕ) :
    floorSum p K = ∑ n ∈ range K, floorTerm p n := by
  unfold floorSum
  rw [←List.sum_toFinset (floorTerm p) List.nodup_range]
  congr 1
  ext n
  simp

theorem finite_sum_bounds (p K : ℕ) :
    (floorSum p K:ℝ)/(M:ℝ) ≤ ∑ n ∈ range K, invPow p 1 n ∧
    (∑ n ∈ range K, invPow p 1 n) ≤ ((floorSum p K:ℝ)+(K:ℝ))/(M:ℝ) := by
  rw [floorSum_eq]
  push_cast
  constructor
  · rw [sum_div]
    exact sum_le_sum (fun n hn => (floor_term_bounds p n).1)
  · have h := sum_le_sum (s:=range K) (fun n hn => (floor_term_bounds p n).2)
    rw [←sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    exact h

#print axioms floorSum2
#print axioms floorSum3
#print axioms floorSum4
#print axioms finite_sum_bounds
end VenezianoEndpoints
