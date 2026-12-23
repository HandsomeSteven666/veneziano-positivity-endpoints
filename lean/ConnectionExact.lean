import ConnGlobal

open scoped BigOperators
open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

theorem rising_zero_positive (k : ℕ) (hk : 0<k) : rising 0 k=0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [rising_start]
  simp

theorem connection_same_zero (n k : ℕ) (hk : 0<k) : connectionCoeff 10 n k=0 := by
  unfold connectionCoeff
  rw [sub_self,rising_zero_positive k hk]
  simp

theorem connection_same_one (n : ℕ) : connectionCoeff 10 n 0=1 := by
  unfold connectionCoeff
  simp only [sub_self,rising,range_zero,prod_empty,Nat.sub_zero,Nat.cast_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one]
  norm_num only [mul_zero,sub_zero]
  change rising (nu 10) n*((n:ℝ)+nu 10)/(nu 10*rising (nu 10+1) n)=1
  rw [add_comm (n:ℝ),←rising_end,←rising_start]
  exact div_self (ne_of_gt (rising_pos _ (by norm_num [nu]) _))

theorem exact_connection_formula : connectionFormulaInput := by
  intro D hD n x
  obtain ⟨hd4,hd10⟩ := hD
  by_cases h10 : D=10
  · subst D
    rw [sum_eq_single 0]
    · simp [connection_same_one]
    · intro b hb hne
      rw [connection_same_zero n b (by omega),zero_mul]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  have hlt : D<10 := by omega
  rw [conn_expansion D n hd4 hlt x]
  let s := (range (n+1)).filter (fun l=>l%2=n%2)
  have he : (∑ l∈range (n+1),connAt D n l*(unG D l).eval x) =
    ∑ l∈s,connA D l ((n-l)/2)*(unG D l).eval x := by
    unfold s
    rw [sum_filter]
    apply sum_congr rfl
    intro l hl
    have hl' : l≤n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    by_cases hp:l%2=n%2 <;> simp [connAt,hl',hp]
  rw [he]
  symm
  apply sum_bij (fun k hk=>n-2*k)
  · intro k hk
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro k1 hk1 k2 hk2 heq
    have hk1' := mem_range.mp hk1
    have hk2' := mem_range.mp hk2
    omega
  · intro l hl
    obtain ⟨hl1,hl2⟩ := mem_filter.mp hl
    have hl' := mem_range.mp hl1
    exact ⟨(n-l)/2,mem_range.mpr (by omega),by omega⟩
  · intro k hk
    have hk' := mem_range.mp hk
    rw [show (n-(n-2*k))/2=k by omega,connA_is_source D n k (by omega)]

#print axioms exact_connection_formula
end
end VenezianoEndpoints
