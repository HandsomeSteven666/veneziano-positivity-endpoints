import RecurrenceSmall
import Difference

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem angular_parity_general (N γ : ℕ) (hN : 2*γ+1≤N) (x : ℝ) :
    residueAngular N γ (-x) = (-1:ℝ)^(N-2*γ-1)*residueAngular N γ x := by
  unfold residueAngular
  simp only [if_neg (not_lt_of_ge hN)]
  rw [←mul_div_assoc,list_range_prod,list_range_prod]
  congr 1
  let k:=N-2*γ-1
  change (∏ j∈range k, (2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*(-x))) =
    (-1:ℝ)^k*(∏ j∈range k, (2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x))
  calc
    _ = ∏ j∈range k, (-1:ℝ)*(2*((γ:ℝ)+1+((k-1-j:ℕ):ℝ))-(N:ℝ)+(N:ℝ)*x) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hk1 : 1≤k := by omega
      have hj1 : j≤k-1 := by omega
      have hkr : (k:ℝ)=(N:ℝ)-2*(γ:ℝ)-1 := by
        dsimp[k]
        push_cast [Nat.cast_sub (by omega : 2*γ≤N),Nat.cast_sub (by omega : 1≤N-2*γ)]
        rfl
      push_cast [Nat.cast_sub hk1,Nat.cast_sub hj1]
      rw [hkr]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_range,prod_range_reflect
        (fun j=>2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x) k]

theorem coefficient_parity_general (D γ N l : ℕ) (hD : 4≤D)
    (hN : 2*γ+1≤N) (hl : l<N) (hpar : l%2≠(N-1)%2) :
    realCoeffs D γ N l=0 := by
  have hbits : l%2≠(N-2*γ-1)%2 := by omega
  let g:=realCoeffs D γ N
  have he (x:ℝ) : residueAngular N γ x=∑ j∈range N,g j*gegen D j x := by
    rw [angular_is_physical]
    exact exactResidueExpansion_full D N γ hD x
  have heq (x:ℝ) : (∑ j∈range N,((-1:ℝ)^j*g j)*gegen D j x)=
      ∑ j∈range N,((-1:ℝ)^(N-2*γ-1)*g j)*gegen D j x := by
    calc
      _ = ∑ j∈range N,g j*gegen D j (-x) := by
        apply sum_congr rfl
        intro j hj
        rw [gegen_parity]
        ring
      _ = _ := by
        rw [←he (-x),angular_parity_general N γ hN x,he x,mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
  have hnid : N-1+1=N := by omega
  have heq' : ∀ x∈Set.Icc (-1:ℝ) 1,
      (∑ j∈range (N-1+1),((-1:ℝ)^j*g j)*gegen D j x)=
        ∑ j∈range (N-1+1),((-1:ℝ)^(N-2*γ-1)*g j)*gegen D j x := by
    intro x hx
    rw [hnid]
    exact heq x
  have h := expansion_unique D (N-1) hD
      (fun j=> (-1:ℝ)^j*g j) (fun j=> (-1:ℝ)^(N-2*γ-1)*g j) heq' l (by omega)
  have hsign : (-1:ℝ)^l ≠ (-1:ℝ)^(N-2*γ-1) := by
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=ℝ) (N-2*γ-1)]
    obtain ha|ha := Nat.mod_two_eq_zero_or_one l <;>
    obtain hb|hb := Nat.mod_two_eq_zero_or_one (N-2*γ-1) <;>
    simp_all <;> norm_num
  change g l=0
  exact (mul_eq_mul_right_iff.mp h).resolve_left hsign

/-- The exact source coefficient representation from Eqs.37--41.
The central difference of the ordinary residue is known internally to be
a positive scalar multiple of the gamma=1 residue, so the hypothesis
asserts the actual two physical coefficients, not an unrelated sequence.
The positive common factor may be existential because it cancels in Eq.35. -/
def recurrenceRepresentationInput : Prop :=
  ∀ N l : ℕ, 6≤N → l<N → l%2=(N-1)%2 →
    let L:ℕ:=(N-l-1)/2
    ∃ h : ℕ→ℝ, ∃ B:ℝ, 0<B ∧ recurrenceHyp L l h ∧
      realCoeffs 10 0 N l=B*h L ∧
      (((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1))*realCoeffs 10 1 N l=4*B*Ssum L h

/-- Eq.35 follows from the exact coefficient representation and the
independently proved recurrence inequality for every L, ell. -/
theorem eq35_from_representation (hrep : recurrenceRepresentationInput) : eq35Input := by
  intro N hN
  let K:ℝ:=((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1)
  let a:ℕ→ℝ:=fun l=>256*(N:ℝ)*realCoeffs 10 0 N l-K*realCoeffs 10 1 N l
  have ha : ∀ l<N,0≤a l := by
    intro l hl
    by_cases hpar:l%2=(N-1)%2
    · obtain ⟨h,B,hB,hr,h0,h1⟩ := hrep N l hN hl hpar
      let L:ℕ:=(N-l-1)/2
      have hNL : l+2*L+1=N := by dsimp[L]; omega
      have hr' := recurrence_uniform L l h (by omega) hr
      have hcast : (l:ℝ)+2*(L:ℝ)+1=(N:ℝ) := by exact_mod_cast hNL
      rw [hcast] at hr'
      change 0≤256*(N:ℝ)*realCoeffs 10 0 N l-K*realCoeffs 10 1 N l
      rw [h0]
      dsimp[K]
      rw [h1]
      have hh := mul_le_mul_of_nonneg_left hr' (show 0≤4*B by positivity)
      nlinarith
    · have h0 := coefficient_parity_general 10 0 N l (by decide) (by omega) hl hpar
      have h1 := coefficient_parity_general 10 1 N l (by decide) (by omega) hl hpar
      dsimp[a]
      rw [h0,h1]
      ring_nf
      norm_num
  refine ⟨a,ha,?_⟩
  intro x
  have hdelta : delta N (residueAngular N 0) x=K*residueAngular N 1 x := by
    have h := delta_residue N 0 (by omega) x
    dsimp[K]
    simpa using h
  have hex (γ:ℕ) : residueAngular N γ x=∑ l∈range N,realCoeffs 10 γ N l*gegen 10 l x := by
    rw [angular_is_physical]
    exact exactResidueExpansion_full 10 N γ (by decide) x
  dsimp only
  rw [hdelta,hex 0,hex 1,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro l hl
  dsimp[a]
  ring

#print axioms coefficient_parity_general
#print axioms eq35_from_representation
end
end VenezianoEndpoints
