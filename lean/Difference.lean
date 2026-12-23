import SourceTail

open Finset
open scoped BigOperators
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def rising (z : ℝ) (m : ℕ) : ℝ := ∏ j ∈ range m, (z+(j:ℝ))

lemma rising_end (z : ℝ) (m : ℕ) :
    rising z (m+1) = rising z m*(z+(m:ℝ)) := by
  unfold rising
  rw [prod_range_succ]

lemma rising_start (z : ℝ) (m : ℕ) :
    rising z (m+1) = z*rising (z+1) m := by
  unfold rising
  rw [prod_range_succ',mul_comm]
  norm_num
  left
  apply prod_congr rfl
  intro j hj
  push_cast
  ring

lemma rising_forward (z : ℝ) (m : ℕ) :
    rising (z+1) (m+1)-rising z (m+1) = ((m:ℝ)+1)*rising (z+1) m := by
  rw [rising_end (z+1),rising_start z]
  ring

theorem rising_central (z : ℝ) (m : ℕ) :
    rising (z+1) (m+2)-2*rising z (m+2)+rising (z-1) (m+2) =
      ((m:ℝ)+2)*((m:ℝ)+1)*rising (z+1) m := by
  have h1 := rising_forward z (m+1)
  have h2 := rising_forward (z-1) (m+1)
  have h3 := rising_forward z m
  have hz : z-1+1=z := by ring
  rw [hz] at h2
  push_cast at h1 h2
  calc
    _ = (rising (z+1) (m+2)-rising z (m+2)) -
        (rising z (m+2)-rising (z-1) (m+2)) := by ring
    _ = _ := by rw [h1,h2]; nlinarith [congrArg (fun y:ℝ=>((m:ℝ)+2)*y) h3]

lemma residue_rising (N γ : ℕ) (hN : 2*γ+1 ≤ N) (u : ℝ) :
    residueU N γ u = rising (u+(γ:ℝ)+1) (N-2*γ-1)/(Nat.factorial (N+γ):ℝ) := by
  unfold residueU rising
  rw [if_neg (not_lt_of_ge hN),list_range_prod]

def centralU (f : ℝ → ℝ) (u : ℝ) : ℝ := f (u+1)-2*f u+f (u-1)

theorem central_residue (N γ : ℕ) (hN : 2*γ+3 ≤ N) (u : ℝ) :
    centralU (residueU N γ) u =
      ((N:ℝ)-2*(γ:ℝ)-1)*((N:ℝ)-2*(γ:ℝ)-2)*((N:ℝ)+(γ:ℝ)+1)*residueU N (γ+1) u := by
  have hN' : 2*γ+1 ≤ N := by omega
  have hN'' : 2*(γ+1)+1 ≤ N := by omega
  let m := N-2*γ-3
  have hm : N-2*γ-1=m+2 := by dsimp [m]; omega
  have hm' : N-2*(γ+1)-1=m := by dsimp [m]; omega
  have hF : (Nat.factorial (N+γ):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N+γ)
  unfold centralU
  rw [residue_rising N γ hN',residue_rising N γ hN',residue_rising N γ hN',
      residue_rising N (γ+1) hN'',hm,hm']
  have e1 : u+1+(γ:ℝ)+1=(u+(γ:ℝ)+1)+1 := by ring
  have e2 : u-1+(γ:ℝ)+1=(u+(γ:ℝ)+1)-1 := by ring
  have e3 : u+((γ+1:ℕ):ℝ)+1=(u+(γ:ℝ)+1)+1 := by push_cast; ring
  rw [e1,e2,e3]
  have hstep : rising ((u+(γ:ℝ)+1)+1) (m+2)/(Nat.factorial (N+γ):ℝ) -
      2*(rising (u+(γ:ℝ)+1) (m+2)/(Nat.factorial (N+γ):ℝ)) +
      rising ((u+(γ:ℝ)+1)-1) (m+2)/(Nat.factorial (N+γ):ℝ) =
      (rising ((u+(γ:ℝ)+1)+1) (m+2)-2*rising (u+(γ:ℝ)+1) (m+2)+
      rising ((u+(γ:ℝ)+1)-1) (m+2))/(Nat.factorial (N+γ):ℝ) := by ring
  rw [hstep,rising_central]
  have hmc : (m:ℝ)=(N:ℝ)-2*(γ:ℝ)-3 := by
    dsimp [m]
    push_cast [Nat.cast_sub (show 2*γ≤N by omega),Nat.cast_sub (show 3≤N-2*γ by omega)]
    ring
  rw [hmc,show N+(γ+1)=N+γ+1 by omega,Nat.factorial_succ]
  push_cast
  have hc : (N:ℝ)+(γ:ℝ)+1 ≠ 0 := by positivity
  field_simp [hF,hc]
  ring

theorem delta_residue (N γ : ℕ) (hN : 2*γ+3 ≤ N) (x : ℝ) :
    delta N (residueAngular N γ) x =
      ((N:ℝ)-2*(γ:ℝ)-1)*((N:ℝ)-2*(γ:ℝ)-2)*((N:ℝ)+(γ:ℝ)+1)*residueAngular N (γ+1) x := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold delta
  simp_rw [angular_is_physical]
  have h1 : (N:ℝ)*(x+2/(N:ℝ)-1)/2=(N:ℝ)*(x-1)/2+1 := by field_simp; ring
  have h2 : (N:ℝ)*(x-2/(N:ℝ)-1)/2=(N:ℝ)*(x-1)/2-1 := by field_simp; ring
  rw [h1,h2]
  exact central_residue N γ hN _

theorem double_delta_identity : doubleDeltaInput := by
  intro N hN x
  have h0 : delta N (residueAngular N 0) =
      (fun x => ((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1)*residueAngular N 1 x) := by
    funext y
    simpa using delta_residue N 0 (by omega) y
  rw [h0]
  have hscale : delta N (fun x => ((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1)*residueAngular N 1 x) x =
      ((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)+1)*delta N (residueAngular N 1) x := by
    unfold delta
    ring
  rw [hscale,delta_residue N 1 (by omega)]
  unfold deltaFactor
  norm_num
  ring

#print axioms double_delta_identity
end
end VenezianoEndpoints
