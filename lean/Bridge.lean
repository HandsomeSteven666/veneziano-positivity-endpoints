import Compute

open Finset
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cast_aRatio (D : ℕ) (hD : validDim D) : (aRat D:ℝ) = aRatio D := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [aRat,aRatio]

theorem cast_bRatio (D : ℕ) (hD : validDim D) : (bRat D:ℝ) = bRatio D := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [bRat,bRatio]

theorem cast_lowerRatio (D : ℕ) (hD : validDim D) : (lowerRat D:ℝ) = lower D := by
  unfold lowerRat lower
  push_cast
  rw [cast_aRatio D hD,cast_bRatio D hD]

theorem satQ (D : ℕ) (hD : validDim D) :
    0 < coeffQ D 0 5 0 ∧ coeffQ D 1 5 0=aRat D*coeffQ D 0 5 0 ∧
    coeffQ D 2 5 0=bRat D*coeffQ D 0 5 0 := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> decide +kernel

theorem actual_saturation (D : ℕ) (hD : validDim D) : Saturates D (realCoeffs D) := by
  obtain ⟨hp,ha,hb⟩ := satQ D hD
  unfold Saturates realCoeffs
  refine ⟨by exact_mod_cast hp,?_,?_⟩
  · rw [←cast_aRatio D hD]
    exact_mod_cast ha
  · rw [←cast_bRatio D hD]
    exact_mod_cast hb

theorem firstMassive (D : ℕ) : 0 < realCoeffs D 0 1 0 := by
  have h : coeffQ D 0 1 0 = 1 := by norm_num [coeffQ,residueCoeffs, Nat.factorial]
  unfold realCoeffs
  rw [h]
  norm_num

theorem finite_from_check (D : ℕ) (hD : validDim D)
    (hchecks : ∀ N, 5 ≤ N → N ≤ cutoff D → checkLevel D N=true) :
    FiniteGap D (realCoeffs D) := by
  intro N l hA hN hne
  obtain ⟨h5,hl,hpar⟩ := hA
  have hc := hchecks N h5 hN
  unfold checkLevel at hc
  have hl' : l ∈ List.range (N-4) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hc l hl'
  simp only [if_pos hpar,if_neg hne,decide_eq_true_eq] at h
  obtain ⟨hp,hb,hg⟩ := h
  unfold realCoeffs coeffQ
  refine ⟨by exact_mod_cast hp,?_⟩
  rw [←cast_lowerRatio D hD]
  exact_mod_cast hg

theorem actual_endpointI (D : ℕ) (hD : validDim D)
    (hpos : BasePositive (realCoeffs D)) (hz : InactiveZero (realCoeffs D))
    (hchecks : ∀ N, 5≤N → N≤cutoff D → checkLevel D N=true)
    (ht : TailInput (realCoeffs D))
    (W0 W2 ε : ℝ) (hW0 : 1 < W0) (hW2 : W2 < 1/1000)
    (he : 0 ≤ ε) (hdefined : 1-ε*W2/W0 ≠ 0) :
    (∀ N l, 0 ≤ typeI (realCoeffs D) W0 W2 ε N l) ↔ ε ≤ 1/bRatio D :=
  endpoints_typeI D _ hD hpos hz (finite_from_check D hD hchecks) ht
    (actual_saturation D hD) W0 W2 ε hW0 hW2 he hdefined (firstMassive D)

theorem actual_endpointII (D : ℕ) (hD : validDim D)
    (hpos : BasePositive (realCoeffs D)) (hz : InactiveZero (realCoeffs D))
    (hchecks : ∀ N, 5≤N → N≤cutoff D → checkLevel D N=true)
    (ht : TailInput (realCoeffs D))
    (lam kap ε : ℝ) (hl : 0 < lam) (hl' : lam < 3/1000)
    (hk : 0 < kap) (he : 0 ≤ ε) :
    (∀ N l, 0 ≤ typeII (realCoeffs D) lam kap ε N l) ↔
      ε ≤ 1/(kap+bRatio D-lam*aRatio D) :=
  endpoints_typeII D _ hD hpos hz (finite_from_check D hD hchecks) ht
    (actual_saturation D hD) lam kap ε hl hl' hk he

#print axioms actual_endpointI
#print axioms actual_endpointII
end
end VenezianoEndpoints
