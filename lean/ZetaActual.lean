import ZetaFinite

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem zeta_split (p K : ℕ) (hs : Summable (invPow p (K+1))) :
    zetaVal p = (∑ n ∈ range K, invPow p 1 n)+ ∑' n, invPow p (K+1) n := by
  have he : (fun n => invPow p 1 (n+K))=invPow p (K+1) := by
    funext n
    unfold invPow
    rw [show 1+(n+K)=K+1+n by omega]
  have ht : Summable (fun n => invPow p 1 (n+K)) := by rw [he]; exact hs
  have h := ht.sum_add_tsum_nat_add'
  unfold zetaVal
  rw [←h,he]

theorem actual_zeta_box : ZetaBox (zetaVal 2) (zetaVal 3) (zetaVal 4) := by
  obtain ⟨hs2,ht2lo,ht2hi⟩ := tail_two 20000 (by decide)
  obtain ⟨hs3,ht3hi⟩ := tail_three 10000 (by decide)
  obtain ⟨hs4,ht4hi⟩ := tail_four 1000 (by decide)
  obtain ⟨h2lo,h2hi⟩ := finite_sum_bounds 2 20000
  obtain ⟨h3lo,h3hi⟩ := finite_sum_bounds 3 10000
  obtain ⟨h4lo,h4hi⟩ := finite_sum_bounds 4 1000
  have ht3lo : 0≤∑' n, invPow 3 10001 n := tsum_nonneg (invPow_nonneg 3 10001)
  have ht4lo : 0≤∑' n, invPow 4 1001 n := tsum_nonneg (invPow_nonneg 4 1001)
  rw [floorSum2] at h2lo h2hi
  rw [floorSum3] at h3lo h3hi
  rw [floorSum4] at h4lo h4hi
  unfold ZetaBox
  rw [zeta_split 2 20000 hs2,zeta_split 3 10000 hs3,zeta_split 4 1000 hs4]
  norm_num [M] at h2lo h2hi h3lo h3hi h4lo h4hi ht2lo ht2hi ht3hi ht4hi
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

#print axioms actual_zeta_box
end
end VenezianoEndpoints
