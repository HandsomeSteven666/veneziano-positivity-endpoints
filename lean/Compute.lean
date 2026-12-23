import Endpoints
import Mathlib.Data.Rat.Defs

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def upper (D l : ℕ) : ℚ := ((l:ℚ)+(D:ℚ)-3)/(2*(l:ℚ)+(D:ℚ)-3)
def lowerX (D l : ℕ) : ℚ := (l:ℚ)/(2*(l:ℚ)+(D:ℚ)-3)

def mulLin (D : ℕ) (c s : ℚ) (a : List ℚ) : List ℚ :=
  (List.range (a.length+1)).map fun l =>
    c*a.getD l 0 + s*((if l=0 then 0 else upper D (l-1)*a.getD (l-1) 0) +
      lowerX D (l+1)*a.getD (l+1) 0)

def residueCoeffs (D N γ : ℕ) : List ℚ :=
  if N < 2*γ+1 then [] else
    let k := N-2*γ-1
    (List.range k).foldl
      (fun a j => mulLin D (2*((γ:ℚ)+1+(j:ℚ))-(N:ℚ)) (N:ℚ) a)
      [1/((2:ℚ)^k*(Nat.factorial (N+γ):ℚ))]

def coeffQ (D γ N l : ℕ) : ℚ := (residueCoeffs D N γ).getD l 0
noncomputable def realCoeffs (D : ℕ) : Coeff := fun γ N l => coeffQ D γ N l

def aRat (D : ℕ) : ℚ :=
  match D with
  | 4 => 11/114 | 5 => 28/197 | 6 => 7/33 | 7 => 304/921
  | 8 => 9/16 | 9 => 68/57 | 10 => 22/3 | _ => 0
def bRat (D : ℕ) : ℚ :=
  match D with
  | 4 => 1/133 | 5 => 64/4137 | 6 => 1/33 | 7 => 128/2149
  | 8 => 1/8 | 9 => 128/399 | 10 => 33/14 | _ => 0
def lowerRat (D : ℕ) : ℚ := bRat D-(3/1000)*aRat D

/-- Each finite level computes both whole vectors once, directly in the
normalized Gegenbauer recurrence basis, not using the Python projection. -/
def checkLevel (D N : ℕ) : Bool :=
  let a := residueCoeffs D N 0
  let b := residueCoeffs D N 2
  (List.range (N-4)).all fun l =>
    if l%2=(N-1)%2 then
      decide (0 < a.getD l 0 ∧ 0 ≤ b.getD l 0 ∧
        if (N,l)=(5,0) then b.getD l 0=bRat D*a.getD l 0
        else b.getD l 0<lowerRat D*a.getD l 0)
    else true

-- Test one difficult level by pure kernel decision.
example : checkLevel 4 20 = true := by decide +kernel
-- Example diagnostic only; no native computation in theorem.
#print axioms checkLevel
end VenezianoEndpoints
