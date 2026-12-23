import PowerSeriesPhysical
import PowerSeriesDelta
open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def phiCoeff (N l k:ℕ) : ℝ := ((N:ℝ)^2/4)^k/
  ((Nat.factorial k:ℝ)*rising ((l:ℝ)+nu 10+1) k)

def projPref (N m l:ℕ) : ℝ :=
  (Nat.factorial m:ℝ)*(N:ℝ)^l*normK 10 l/
    ((2:ℝ)^l*rising (nu 10) l)

lemma rising_split (a:ℝ) (l k:ℕ) :
    rising a (l+k)=rising a l*rising (a+l) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [show l+(k+1)=l+k+1 by omega,rising_end,rising_end,ih]
    push_cast
    ring

lemma proj_term (N m l k:ℕ) :
    (Nat.factorial m:ℝ)*(PowerSeries.coeff ℚ (m-(l+2*k)) (PS.G (m+1)):ℝ)/
      (Nat.factorial (l+2*k):ℝ)*(N:ℝ)^(l+2*k)*monA 10 l k*normK 10 l =
    projPref N m l*(PowerSeries.coeff ℚ (m-(l+2*k)) (PS.G (m+1)):ℝ)*phiCoeff N l k := by
  have hv:0<nu 10 := by norm_num [nu]
  have hv':0<(l:ℝ)+nu 10+1 := by positivity
  have hr : rising (nu 10) (l+k+1)=rising (nu 10) l*(nu 10+l)*rising ((l:ℝ)+nu 10+1) k := by
    rw [show l+k+1=l+1+k by omega,rising_split,rising_end]
    push_cast
    rw [show nu 10+((l:ℝ)+1)=(l:ℝ)+nu 10+1 by ring]
  have hn : (Nat.factorial (l+2*k):ℝ)≠0 := by positivity
  have hk : (Nat.factorial k:ℝ)≠0 := by positivity
  have hR : rising (nu 10) l ≠ 0 := ne_of_gt (rising_pos _ hv l)
  have hP : rising ((l:ℝ)+nu 10+1) k ≠ 0 := ne_of_gt (rising_pos _ hv' k)
  have hZ : (l:ℝ)+nu 10≠0 := by positivity
  have hA : monA 10 l k =
      (Nat.factorial (l+2*k):ℝ)/((2:ℝ)^(l+2*k)*(Nat.factorial k:ℝ)*rising (nu 10) l*rising ((l:ℝ)+nu 10+1) k) := by
    unfold monA
    rw [hr,show nu 10+(l:ℝ)=(l:ℝ)+nu 10 by ring]
    have h2:(2:ℝ)^(l+2*k)≠0 := by positivity
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  rw [hA]
  unfold projPref phiCoeff
  rw [pow_add (N:ℝ),pow_mul (N:ℝ),pow_add (2:ℝ),pow_mul (2:ℝ),div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  field_simp [hn,hk,hR,hP,show (2:ℝ)^l≠0 by positivity,show (4:ℝ)^k≠0 by positivity]
  ring

theorem projected_convolution (N m l L:ℕ) (hm:m=l+2*L) :
    genProjected N m l =
      projPref N m l * ∑ k∈range (L+1),
        (PowerSeries.coeff ℚ (2*(L-k)) (PS.G (m+1)):ℝ)*phiCoeff N l k := by
  unfold genProjected
  let f : ℕ→ℕ := fun k=>l+2*k
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hsub : (range (L+1)).image f ⊆ range (m+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (by dsimp [f]; have := mem_range.mp hk; omega)
  rw [←sum_subset hsub]
  · rw [sum_image (fun _ _ _ _ he=>hf he),mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkl:k≤L := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp [f]
    have hmon : monAt 10 (l+2*k) l=monA 10 l k := by
      unfold monAt
      rw [if_pos ⟨by omega,by omega⟩,show (l+2*k-l)/2=k by omega]
    rw [hmon,proj_term]
    rw [show m-(l+2*k)=2*(L-k) by omega]
    ring
  · intro j hj hn
    have he : ¬(l≤j ∧ l%2=j%2) := by
      intro h
      apply hn
      refine mem_image.mpr ⟨(j-l)/2,mem_range.mpr ?_,?_⟩
      · have := mem_range.mp hj
        omega
      · dsimp [f]; omega
    simp [monAt,he]

#print axioms projected_convolution
end
end VenezianoEndpoints
