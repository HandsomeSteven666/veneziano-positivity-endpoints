import Expansion

open scoped BigOperators Polynomial
open Finset Polynomial Set
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def residueAngular (N γ : ℕ) (x : ℝ) : ℝ :=
  if N < 2*γ+1 then 0 else
    let k := N-2*γ-1
    ((List.range k).map (fun (j : ℕ) => 2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x)).prod /
      ((2:ℝ)^k*(Nat.factorial (N+γ):ℝ))

def residueU (N γ : ℕ) (u : ℝ) : ℝ :=
  if N < 2*γ+1 then 0 else
    ((List.range (N-2*γ-1)).map fun (j : ℕ) => u+(γ:ℝ)+1+(j:ℝ)).prod /
      (Nat.factorial (N+γ):ℝ)

lemma list_single (D : ℕ) (c : ℚ) (x : ℝ) :
    listExpansion D [c] x = (c:ℝ) := by simp [listExpansion,gegen]

lemma expand_foldl (D N γ : ℕ) (hD : 4 ≤ D) (js : List ℕ) (a : List ℚ) (x : ℝ) :
    listExpansion D (js.foldl (fun a (j : ℕ) => mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a) a) x =
    listExpansion D a x * (js.map (fun (j : ℕ) => 2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x)).prod := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons]
    rw [ih,expansion_mulLin D hD]
    push_cast
    ring

lemma foldl_coe (D N γ : ℕ) (js : List ℕ) (a : List ℚ) :
    (List.foldl (fun a (j : ℚ) => mulLin D (2*((γ:ℚ)+1+j)-(N:ℚ)) (N:ℚ) a) a
      (js : List ℚ)) =
    js.foldl (fun a (j : ℕ) => mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a) a := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    change (List.foldl (fun a (j : ℚ) => mulLin D (2*((γ:ℚ)+1+j)-(N:ℚ)) (N:ℚ) a)
      (mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a) (js : List ℚ)) =
      js.foldl (fun a (j : ℕ) => mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a)
        (mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a)
    exact ih _

theorem exactResidueExpansion (D N γ : ℕ) (hD : 4 ≤ D) (x : ℝ) :
    listExpansion D (residueCoeffs D N γ) x = residueAngular N γ x := by
  unfold residueCoeffs residueAngular
  split
  · simp [listExpansion]
  · dsimp only
    rw [foldl_coe,expand_foldl D N γ hD, list_single]
    push_cast
    ring

lemma product_double (js : List ℕ) (N γ : ℕ) (x : ℝ) :
    ((js.map (fun (j : ℕ) => 2*((γ:ℝ)+1+(j:ℝ))-(N:ℝ)+(N:ℝ)*x)).prod) =
      2^js.length * ((js.map fun (j : ℕ) => (N:ℝ)*(x-1)/2+(γ:ℝ)+1+(j:ℝ)).prod) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [ih]
    ring

theorem angular_is_physical (N γ : ℕ) (x : ℝ) :
    residueAngular N γ x = residueU N γ ((N:ℝ)*(x-1)/2) := by
  unfold residueAngular residueU
  split
  · rfl
  · dsimp only
    rw [product_double, List.length_range]
    have h2 : (2:ℝ)^(N-2*γ-1) ≠ 0 := by positivity
    have hf : (Nat.factorial (N+γ):ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (N+γ)
    field_simp
    ring

lemma fold_length (D N γ : ℕ) (js : List ℕ) (a : List ℚ) :
    (js.foldl (fun a (j : ℕ) => mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a) a).length =
      a.length+js.length := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,len_mulLin,List.length_cons]
    omega

theorem coeff_length (D N γ : ℕ) (h : 2*γ+1 ≤ N) :
    (residueCoeffs D N γ).length = N-2*γ := by
  unfold residueCoeffs
  simp only [if_neg (not_lt_of_ge h),foldl_coe,fold_length,List.length_cons,List.length_nil,List.length_range]
  omega

theorem coeff_degree_zero (D γ N l : ℕ) (h : N-2*γ ≤ l) :
    coeffQ D γ N l=0 := by
  unfold coeffQ
  by_cases hN : N < 2*γ+1
  · simp [residueCoeffs,hN]
  · exact getD_default _ _ (by rw [coeff_length D N γ (Nat.le_of_not_gt hN)]; exact h)

theorem exactResidueExpansion_full (D N γ : ℕ) (hD : 4 ≤ D) (x : ℝ) :
    residueU N γ ((N:ℝ)*(x-1)/2) =
      ∑ l ∈ range N, realCoeffs D γ N l*gegen D l x := by
  rw [←angular_is_physical,←exactResidueExpansion D N γ hD]
  unfold listExpansion
  let a := residueCoeffs D N γ
  have hlen : a.length ≤ N := by
    by_cases hN : N < 2*γ+1
    · simp [a,residueCoeffs,hN]
    · dsimp [a]; rw [coeff_length D N γ (Nat.le_of_not_gt hN)]; omega
  change (∑ l ∈ range a.length, (a.getD l 0:ℝ)*gegen D l x) =
      ∑ l ∈ range N, (a.getD l 0:ℝ)*gegen D l x
  apply sum_subset
  · exact range_subset.mpr hlen
  · intro l hl hnot
    have h : a.length ≤ l := Nat.le_of_not_gt (fun hh => hnot (mem_range.mpr hh))
    rw [getD_default a 0 h]
    norm_num

#print axioms exactResidueExpansion_full
end
end VenezianoEndpoints
