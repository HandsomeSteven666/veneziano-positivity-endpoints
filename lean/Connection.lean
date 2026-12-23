import DeltaPos

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def nu (D : ℕ) : ℝ := ((D:ℝ)-3)/2

/-- Exact unnormalized Gegenbauer connection coefficient from WWZ Eq.33. -/
def connectionCoeff (D n k : ℕ) : ℝ :=
  rising (nu 10-nu D) k * rising (nu 10) (n-k) *
    ((n:ℝ)-2*(k:ℝ)+nu D) /
    (nu D*(Nat.factorial k:ℝ)*rising (nu D+1) (n-k))

/-- The single exact polynomial connection identity (Eq.33).
Its sign implications are proved below, not postulated. -/
def connectionFormulaInput : Prop :=
  ∀ D : ℕ, validDim D → ∀ n : ℕ, ∀ x : ℝ,
    (unG 10 n).eval x =
      ∑ k ∈ range (n/2+1), connectionCoeff D n k*(unG D (n-2*k)).eval x

lemma rising_nonneg (z : ℝ) (hz : 0≤z) (m : ℕ) : 0≤rising z m := by
  unfold rising
  exact prod_nonneg (fun j hj => by positivity)

lemma rising_pos (z : ℝ) (hz : 0<z) (m : ℕ) : 0<rising z m := by
  unfold rising
  exact prod_pos (fun j hj => by positivity)

theorem connection_coeff_nonneg (D n k : ℕ) (hD : validDim D) (hk : k≤n/2) :
    0≤connectionCoeff D n k := by
  obtain ⟨hd4,hd10⟩ := hD
  have hd4r : (4:ℝ)≤D := by exact_mod_cast hd4
  have hd10r : (D:ℝ)≤10 := by exact_mod_cast hd10
  have hν : 0<nu D := by unfold nu; linarith
  have hν10 : 0<nu 10 := by norm_num [nu]
  have hδ : 0≤nu 10-nu D := by unfold nu; linarith
  have h2k : (2:ℝ)*k≤n := by exact_mod_cast (show 2*k≤n by omega)
  have hfactor : 0≤(n:ℝ)-2*(k:ℝ)+nu D := by linarith
  unfold connectionCoeff
  exact div_nonneg (mul_nonneg (mul_nonneg (rising_nonneg _ hδ _) (rising_pos _ hν10 _).le) hfactor)
    (mul_nonneg (mul_nonneg hν.le (by positivity)) (rising_pos _ (by positivity) _).le)

theorem connection_from_formula (hform : connectionFormulaInput) : connectionInput := by
  intro D N hD f hf
  have hpos : ∀ n < N, posN D N (gegen 10 n) := by
    intro n hn
    have h10 : 4≤10 := by decide
    have hnorm := normK_pos 10 n h10
    have hsum := pos_sum (range (n/2+1)) (fun k x=>
      (connectionCoeff D n k*normK D (n-2*k))*gegen D (n-2*k) x)
      (fun k hk=>pos_scale (pos_basis D N (n-2*k) (by omega))
        (mul_nonneg (connection_coeff_nonneg D n k hD (Nat.lt_succ_iff.mp (mem_range.mp hk))) (normK_pos D _ hD.1).le))
    have hscaled := pos_scale hsum (by positivity : 0≤1/normK 10 n)
    convert hscaled using 1
    funext x
    have hf' := hform D hD n x
    simp_rw [eval_unG D _ hD.1,eval_unG 10 n h10] at hf'
    have heq : (∑ k ∈ range (n/2+1), (connectionCoeff D n k*normK D (n-2*k))*gegen D (n-2*k) x) =
        ∑ k ∈ range (n/2+1), connectionCoeff D n k*(normK D (n-2*k)*gegen D (n-2*k) x) := by
      apply sum_congr rfl
      intro k hk
      ring
    rw [heq,←hf']
    field_simp [ne_of_gt hnorm]
  obtain ⟨a,ha,hea⟩ := hf
  have hsum := pos_sum (range N) (fun l x=>a l*gegen 10 l x)
    (fun l hl => pos_scale (hpos l (mem_range.mp hl)) (ha l (mem_range.mp hl)))
  convert hsum using 1
  funext x
  exact hea x

#print axioms connection_coeff_nonneg
#print axioms connection_from_formula
end
end VenezianoEndpoints
