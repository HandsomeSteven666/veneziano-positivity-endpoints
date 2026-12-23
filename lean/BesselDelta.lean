import BesselConvolution
open scoped BigOperators PowerSeries
open Finset PowerSeries
namespace VenezianoEndpoints.PS
noncomputable section
set_option maxHeartbeats 0

def V : F := E 2+E (-2)-2
def vQ (r:ℕ) : ℚ := (2:ℚ)^(2*r-1)/(Nat.factorial (2*r):ℚ)
lemma vQ_cast (r:ℕ) : (vQ r:ℝ)=vCoeff r := by unfold vQ vCoeff; push_cast; rfl

lemma V_even (r:ℕ) (hr:0<r) : coeff ℚ (2*r) V=4*vQ r := by
  unfold V vQ
  rw [map_sub,map_add,coeff_E,coeff_E,show (2:F)=C ℚ 2 by norm_num [map_ofNat]]
  rw [coeff_C,if_neg (by omega : 2*r≠0)]
  rw [neg_pow,show (-1:ℚ)^(2*r)=1 by rw [pow_mul];norm_num]
  rw [show 2*r=2*r-1+1 by omega,pow_succ]
  rw [show 2*r-1+1=2*r by omega]
  ring

lemma V_odd (r:ℕ) : coeff ℚ (2*r+1) V=0 := by
  unfold V
  rw [map_sub,map_add,coeff_E,coeff_E,show (2:F)=C ℚ 2 by norm_num [map_ofNat]]
  rw [coeff_C,if_neg (by omega : 2*r+1≠0)]
  rw [neg_pow,pow_succ (-1:ℚ),show (-1:ℚ)^(2*r)=1 by rw [pow_mul];norm_num]
  ring

lemma V_zero : coeff ℚ 0 V=0 := by
  unfold V
  rw [map_sub,map_add,coeff_E,coeff_E,show (2:F)=C ℚ 2 by norm_num [map_ofNat],coeff_zero_C]
  norm_num

theorem V_conv (A:F) (L:ℕ) : coeff ℚ (2*L) (V*A) =
    4*∑ k∈range L,vQ (k+1)*coeff ℚ (2*(L-1-k)) A := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ k∈range (2*L+1),coeff ℚ k V*coeff ℚ (2*L-k) A)=_
  let f : ℕ→ℕ := fun k=>2*(k+1)
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hsub : (range L).image f ⊆ range (2*L+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (by dsimp [f]; have := mem_range.mp hk; omega)
  rw [←sum_subset hsub]
  · rw [sum_image (fun _ _ _ _ he=>hf he),mul_sum]
    apply sum_congr rfl
    intro k hk
    dsimp [f]
    rw [V_even _ (by omega),show 2*L-2*(k+1)=2*(L-1-k) by omega]
    ring
  · intro j hj hn
    by_cases h0:j=0
    · rw [h0,V_zero,zero_mul]
    · have hodd:j%2≠0 := by
        intro hh
        apply hn
        refine mem_image.mpr ⟨j/2-1,mem_range.mpr ?_,?_⟩
        · have := mem_range.mp hj; omega
        · dsimp [f]; omega
      have hj':j=2*(j/2)+1 := by omega
      rw [show coeff ℚ j V=0 by conv_lhs => rw [hj']; exact V_odd _,zero_mul]

theorem H_delta_conv (N l L:ℕ) (hN:2≤N) (hL:1≤L) :
    (coeff ℚ (2*(L-1)) (G (N-2)*Phi N l):ℝ)=Ssum L (hSeq N l) := by
  have h := G_delta (N-2)
  rw [show N-2+2=N by omega] at h
  have he : V*H N l=C ℚ 4*X^2*(G (N-2)*Phi N l) := by
    unfold H V
    calc
      _ = (G N*(E 2+E (-2)-2))*Phi N l := by ring
      _ = _ := by rw [h];ring
  have hc := congrArg (coeff ℚ (2*L)) he
  rw [V_conv,mul_assoc,coeff_C_mul,show 2*L=2*(L-1)+2 by omega,coeff_X_pow_mul] at hc
  have hc' : ∑ k∈range L,vQ (k+1)*coeff ℚ (2*(L-1-k)) (H N l) =
      coeff ℚ (2*(L-1)) (G (N-2)*Phi N l) := by
    -- only the right-hand coefficient needs the shifted index; recover original sum indices.
    linarith
  rw [←hc']
  push_cast
  simp [vQ_cast,Ssum,hSeq]

#print axioms H_delta_conv
end
end VenezianoEndpoints.PS
