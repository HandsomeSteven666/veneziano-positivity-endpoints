import Compute
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

lemma getD_elem {α : Type} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  induction l generalizing n with
  | nil => simp at hn
  | cons hd tl ih =>
    cases n
    · rfl
    · exact ih (by simpa using hn)

lemma getD_default {α : Type} (l : List α) (d : α) {n : ℕ} (hn : l.length ≤ n) :
    l.getD n d = d := by
  induction l generalizing n with
  | nil => rfl
  | cons hd tl ih =>
    cases n
    · simp at hn
    · exact ih (by simpa using hn)

/-- Normalized Gegenbauer basis (nu=(D-3)/2), in the physical real angle x. -/
def gegen (D : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => ((2*(n:ℝ)+(D:ℝ)-1)*x*gegen D (n+1) x -
      ((n:ℝ)+1)*gegen D n x)/((n:ℝ)+(D:ℝ)-2)

theorem gegen_mul_x (D l : ℕ) (x : ℝ) (hD : 4 ≤ D) :
    x*gegen D l x =
      (upper D l : ℝ)*gegen D (l+1) x +
      (lowerX D l : ℝ)*gegen D (l-1) x := by
  have hDr : (4:ℝ) ≤ D := by exact_mod_cast hD
  cases l with
  | zero =>
    have hn : (D:ℝ)-3 ≠ 0 := by linarith
    push_cast
    simp [upper,lowerX,gegen]
    push_cast
    field_simp
  | succ k =>
    have h1 : 2*(k:ℝ)+(D:ℝ)-1 ≠ 0 := by linarith [show (0:ℝ) ≤ k by positivity]
    have h2 : (k:ℝ)+(D:ℝ)-2 ≠ 0 := by linarith
    rw [show k.succ+1=k+2 by omega,gegen]
    have hu : (upper D k.succ : ℝ) = ((k:ℝ)+(D:ℝ)-2)/(2*(k:ℝ)+(D:ℝ)-1) := by
      unfold upper
      push_cast
      ring_nf
    have hv : (lowerX D k.succ : ℝ) = ((k:ℝ)+1)/(2*(k:ℝ)+(D:ℝ)-1) := by
      unfold lowerX
      push_cast
      ring_nf
    rw [hu,hv]
    simp only [Nat.succ_sub_one]
    field_simp [h1,h2]
    ring

theorem gegen_one (D n : ℕ) (hD : 4 ≤ D) : gegen D n 1 = 1 := by
  have hDr : (4:ℝ) ≤ D := by exact_mod_cast hD
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    rw [gegen,h0,h1]
    have h : (n:ℝ)+(D:ℝ)-2 ≠ 0 := by linarith
    field_simp
    ring

def listExpansion (D : ℕ) (a : List ℚ) (x : ℝ) : ℝ :=
  ∑ l ∈ range a.length, (a.getD l 0:ℝ)*gegen D l x

lemma len_mulLin (D : ℕ) (c s : ℚ) (a : List ℚ) :
    (mulLin D c s a).length = a.length+1 := by simp [mulLin]

lemma getD_mulLin (D : ℕ) (c s : ℚ) (a : List ℚ) (l : ℕ) (hl : l < a.length+1) :
    (mulLin D c s a).getD l 0 =
      c*a.getD l 0 + s*((if l=0 then 0 else upper D (l-1)*a.getD (l-1) 0) +
      lowerX D (l+1)*a.getD (l+1) 0) := by
  rw [getD_elem _ _ (by simpa [len_mulLin] using hl)]
  simp [mulLin]

theorem expansion_mulLin (D : ℕ) (hD : 4 ≤ D) (a : List ℚ) (c s : ℚ) (x : ℝ) :
    listExpansion D (mulLin D c s a) x =
      ((c:ℝ)+(s:ℝ)*x)*listExpansion D a x := by
  let A : ℕ → ℝ := fun j => a.getD j 0
  let U : ℕ → ℝ := fun j => upper D j
  let V : ℕ → ℝ := fun j => lowerX D j
  let P : ℕ → ℝ := fun j => gegen D j x
  have hA : ∀ j ≥ a.length, A j=0 := by
    intro j hj
    change (a.getD j 0:ℝ) = 0
    rw [getD_default a 0 hj]
    norm_num
  have hV0 : V 0 = 0 := by simp [V,lowerX]
  have hrec : ∀ l, x*P l = U l*P (l+1)+V l*P (l-1) :=
    fun l => gegen_mul_x D l x hD
  unfold listExpansion
  rw [len_mulLin]
  have he : (∑ l ∈ range (a.length+1), ((mulLin D c s a).getD l 0:ℝ)*gegen D l x) =
      ∑ l ∈ range (a.length+1),
        (((c:ℝ)*A l+(s:ℝ)*((if l=0 then 0 else U (l-1)*A (l-1))+V (l+1)*A (l+1)))*P l) := by
    apply sum_congr rfl
    intro l hl
    rw [getD_mulLin D c s a l (mem_range.mp hl)]
    by_cases h : l=0 <;> simp [h,A,U,V,P]
  rw [he]
  have hc : (∑ l ∈ range (a.length+1), A l*P l) = ∑ l ∈ range a.length, A l*P l := by
    rw [sum_range_succ, hA _ le_rfl,zero_mul,add_zero]
  have hu : (∑ l ∈ range (a.length+1), (if l=0 then 0 else U (l-1)*A (l-1))*P l) =
      ∑ l ∈ range a.length, U l*A l*P (l+1) := by
    rw [sum_range_succ']
    simp
  have hv : (∑ l ∈ range (a.length+1), V (l+1)*A (l+1)*P l) =
      ∑ l ∈ range a.length, V l*A l*P (l-1) := by
    have h := sum_range_succ' (fun l => V l*A l*P (l-1)) (a.length+1)
    simp only [Nat.add_sub_cancel, hV0,zero_mul,add_zero] at h
    rw [←h]
    rw [sum_range_succ _ (a.length+1),sum_range_succ _ a.length, hA _ le_rfl,
      hA _ (by omega : a.length ≤ a.length+1)]
    simp
  have hx : (∑ l ∈ range a.length, U l*A l*P (l+1)) +
      (∑ l ∈ range a.length, V l*A l*P (l-1)) =
      x*(∑ l ∈ range a.length, A l*P l) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro l hl
    calc
      _ = A l*(U l*P (l+1)+V l*P (l-1)) := by ring
      _ = _ := by rw [←hrec]; ring
  have hr : (∑ l ∈ range (a.length+1),
        (((c:ℝ)*A l+(s:ℝ)*((if l=0 then 0 else U (l-1)*A (l-1))+V (l+1)*A (l+1)))*P l)) =
      (c:ℝ)*(∑ l ∈ range (a.length+1), A l*P l) +
      (s:ℝ)*((∑ l ∈ range (a.length+1), (if l=0 then 0 else U (l-1)*A (l-1))*P l) +
      (∑ l ∈ range (a.length+1), V (l+1)*A (l+1)*P l)) := by
    simp only [add_mul,mul_add,sum_add_distrib,mul_sum]
    apply congrArg₂ (·+·)
    · apply sum_congr rfl; intro l hl; ring
    · apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro l hl <;> ring
  rw [hr,hc,hu,hv,hx]
  change (c:ℝ)*(∑ l ∈ range a.length, A l*P l) +
      (s:ℝ)*(x*(∑ l ∈ range a.length, A l*P l)) =
      ((c:ℝ)+(s:ℝ)*x)*(∑ l ∈ range a.length, A l*P l)
  ring

#print axioms expansion_mulLin
end
end VenezianoEndpoints
