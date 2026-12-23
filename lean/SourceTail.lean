import Support
import Bridge

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def posN (D N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ l < N, 0 ≤ a l) ∧ ∀ x, f x=∑ l ∈ range N, a l*gegen D l x

lemma pos_add {D N : ℕ} {f g : ℝ → ℝ} (hf : posN D N f) (hg : posN D N g) :
    posN D N (fun x => f x+g x) := by
  obtain ⟨a,ha,hea⟩ := hf
  obtain ⟨b,hb,heb⟩ := hg
  refine ⟨fun l => a l+b l,fun l hl => add_nonneg (ha l hl) (hb l hl),?_⟩
  intro x
  dsimp only
  rw [hea,heb]
  simp_rw [add_mul,sum_add_distrib]

lemma pos_scale {D N : ℕ} {f : ℝ → ℝ} (hf : posN D N f) {c : ℝ} (hc : 0 ≤ c) :
    posN D N (fun x => c*f x) := by
  obtain ⟨a,ha,hea⟩ := hf
  refine ⟨fun l => c*a l,fun l hl => mul_nonneg hc (ha _ hl),?_⟩
  intro x
  dsimp only
  rw [hea,mul_sum]
  simp_rw [mul_assoc]

/-- Central second difference in u, expressed in x=1+2u/N. -/
def delta (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x+2/(N:ℝ))-2*f x+f (x-2/(N:ℝ))

def eq35Input : Prop :=
  ∀ N : ℕ, 6 ≤ N →
  posN 10 N (fun x => 256*(N:ℝ)*residueAngular N 0 x-delta N (residueAngular N 0) x)

def deltaPreservesInput : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ f, posN 10 N f → posN 10 N (delta N f)

def connectionInput : Prop :=
  ∀ D N : ℕ, validDim D → ∀ f, posN 10 N f → posN D N f

def deltaFactor (N : ℕ) : ℝ :=
  ((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)-3)*((N:ℝ)-4)

def doubleDeltaInput : Prop :=
  ∀ N : ℕ, 6 ≤ N → ∀ x,
    delta N (delta N (residueAngular N 0)) x = deltaFactor N*residueAngular N 2 x

theorem tail_from_source (D : ℕ) (hD : validDim D)
    (heq : eq35Input) (hpres : deltaPreservesInput)
    (hconn : connectionInput) (hid : doubleDeltaInput) :
    TailInput (realCoeffs D) := by
  intro N l hN
  have hD4 := hD.1
  have hn : (6:ℝ) ≤ N := by exact_mod_cast hN
  let c : ℝ := 256*(N:ℝ)
  let K : ℝ := deltaFactor N
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 < K := by
    dsimp [K,deltaFactor]
    have h1 : 0 < (N:ℝ)^2-1 := by nlinarith
    have h2 : 0 < (N:ℝ)^2-4 := by nlinarith
    exact mul_pos (mul_pos (mul_pos h1 h2) (by linarith)) (by linarith)
  have h1 : posN 10 N (fun x => c*residueAngular N 0 x-delta N (residueAngular N 0) x) := heq N hN
  have hp := hpres N hN _ h1
  have h2 : posN 10 N (fun x => c*delta N (residueAngular N 0) x-
      delta N (delta N (residueAngular N 0)) x) := by
    convert hp using 1
    funext x
    unfold delta
    ring
  have h3 := pos_scale h1 hc
  have h4 := pos_add h3 h2
  have h5 : posN 10 N (fun x => c^2*residueAngular N 0 x-K*residueAngular N 2 x) := by
    convert h4 using 1
    funext x
    rw [hid N hN x]
    dsimp [K]
    ring
  have h6 := pos_scale h5 (show 0 ≤ 1/K by positivity)
  have h7 : posN 10 N (fun x => tail N*residueAngular N 0 x-residueAngular N 2 x) := by
    convert h6 using 1
    funext x
    rw [tail_formula _ hn]
    dsimp [c,K,deltaFactor] at *
    have hK0 := ne_of_gt hK
    rw [show (256*(N:ℝ))^2=65536*(N:ℝ)^2 by ring]
    field_simp [hK0]
  obtain ⟨a,ha,hea⟩ := hconn D N hD _ h7
  by_cases hl : l < N
  · have hnid : N-1+1=N := by omega
    have hres (γ : ℕ) (x : ℝ) :
      residueAngular N γ x = ∑ j ∈ range N, realCoeffs D γ N j*gegen D j x := by
      rw [angular_is_physical]
      exact exactResidueExpansion_full D N γ hD4 x
    have hsp : ∀ x ∈ Set.Icc (-1:ℝ) 1, (∑ j ∈ range (N-1+1), a j*gegen D j x) =
        ∑ j ∈ range (N-1+1), (tail N*realCoeffs D 0 N j-realCoeffs D 2 N j)*gegen D j x := by
      intro x hx
      rw [hnid,←hea x]
      dsimp only
      rw [hres 0 x,hres 2 x,mul_sum]
      simp only [sub_mul,sum_sub_distrib]
      apply congrArg₂ (·-·) _ rfl
      apply sum_congr rfl
      intro j hj
      ring
    have hh := expansion_unique D (N-1) hD4 a
      (fun j=>tail N*realCoeffs D 0 N j-realCoeffs D 2 N j) hsp l (by omega)
    have hh' := ha l hl
    dsimp only at hh
    linarith
  · unfold realCoeffs
    rw [coeff_degree_zero D 0 N l (by omega),coeff_degree_zero D 2 N l (by omega)]
    norm_num

#print axioms tail_from_source
end
end VenezianoEndpoints
