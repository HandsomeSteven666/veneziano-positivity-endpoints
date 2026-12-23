import BesselSeries
open scoped PowerSeries BigOperators
open Finset PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def H (N l:ℕ) : F := G N * Phi N l

theorem phi_conv (A:F) (N l L:ℕ) :
    coeff ℚ (2*L) (A*Phi N l) =
    ∑ k∈range (L+1),coeff ℚ (2*(L-k)) A*phiQ N l k := by
  rw [mul_comm A (Phi N l),coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ k∈range (2*L+1),coeff ℚ k (Phi N l)*coeff ℚ (2*L-k) A)=_
  let f : ℕ→ℕ := fun k=>2*k
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hsub : (range (L+1)).image f ⊆ range (2*L+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (by dsimp [f]; have := mem_range.mp hk; omega)
  rw [←sum_subset hsub]
  · rw [sum_image (fun _ _ _ _ he=>hf he)]
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    rw [Phi_even,show 2*L-2*k=2*(L-k) by omega,mul_comm]
  · intro j hj hn
    have hodd:j%2≠0 := by
      intro hh
      apply hn
      refine mem_image.mpr ⟨j/2,mem_range.mpr ?_,?_⟩
      · have := mem_range.mp hj; omega
      · dsimp [f]; omega
    have hj':j=2*(j/2)+1 := by omega
    rw [show coeff ℚ j (Phi N l)=0 by conv_lhs => rw [hj']; exact Phi_odd _ _ _,zero_mul]

def hSeq (N l p:ℕ) : ℝ := (coeff ℚ (2*p) (H N l):ℝ)

theorem hSeq_zero (N l:ℕ) : hSeq N l 0=1 := by
  unfold hSeq H
  rw [show 2*0=0 by rfl,coeff_zero_eq_constantCoeff_apply,map_mul,Phi_const,
    ←coeff_zero_eq_constantCoeff_apply,G_const]
  norm_num

theorem actual_H (N γ l L:ℕ) (hN:2*γ+1≤N) (hm:N-2*γ-1=l+2*L) :
    realCoeffs 10 γ N l =
      (projPref N (N-2*γ-1) l/((2:ℝ)^(N-2*γ-1)*(Nat.factorial (N+γ):ℝ)))*
        (coeff ℚ (2*L) (G (N-2*γ)*Phi N l):ℝ) := by
  rw [actual_projection N γ l hN (by omega),projected_convolution N _ l L hm,phi_conv]
  rw [show N-2*γ-1+1=N-2*γ by omega]
  push_cast
  simp only [phiQ_cast]
  ring

#print axioms actual_H
end
end VenezianoEndpoints.PS
