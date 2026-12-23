import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def aRatio (D : ℕ) : ℝ :=
  match D with
  | 4 => 11/114 | 5 => 28/197 | 6 => 7/33 | 7 => 304/921
  | 8 => 9/16 | 9 => 68/57 | 10 => 22/3 | _ => 0

def bRatio (D : ℕ) : ℝ :=
  match D with
  | 4 => 1/133 | 5 => 64/4137 | 6 => 1/33 | 7 => 128/2149
  | 8 => 1/8 | 9 => 128/399 | 10 => 33/14 | _ => 0

def cutoff (D : ℕ) : ℕ :=
  match D with
  | 4 => 56 | 5 => 47 | 6 => 40 | 7 => 34
  | 8 => 28 | 9 => 23 | 10 => 14 | _ => 0

def lower (D : ℕ) : ℝ := bRatio D-(3/1000)*aRatio D
def validDim (D : ℕ) : Prop := 4 ≤ D ∧ D ≤ 10
def active (N l : ℕ) : Prop := 5 ≤ N ∧ l ≤ N-5 ∧ l%2=(N-1)%2

def tail (n : ℝ) : ℝ := 65536 / ((n-1/n)*(n-4/n)*(n-3)*(n-4))

theorem tail_formula (n : ℝ) (hn : 6 ≤ n) :
    tail n = 65536*n^2/((n^2-1)*(n^2-4)*(n-3)*(n-4)) := by
  have h0 : n ≠ 0 := by linarith
  have h1 : n^2-1 ≠ 0 := by nlinarith
  have h2 : n^2-4 ≠ 0 := by nlinarith
  have h3 : n-3 ≠ 0 := by linarith
  have h4 : n-4 ≠ 0 := by linarith
  have hm1 : n-1/n ≠ 0 := by
    have hp : 1/n ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hm2 : n-4/n ≠ 0 := by
    have hp : 1/n ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) hn
    rw [div_eq_mul_one_div]
    linarith
  unfold tail
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1 hm2) h3) h4)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)).mpr
  field_simp [h0]
  ring

lemma denom_pos {n : ℝ} (hn : 6 ≤ n) :
    0 < (n-1/n)*(n-4/n)*(n-3)*(n-4) := by
  have hp : 1/n ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) hn
  apply mul_pos
  · apply mul_pos
    · apply mul_pos
      · linarith
      · rw [div_eq_mul_one_div]; linarith
    · linarith
  · linarith

theorem tail_antitone {n m : ℝ} (hn : 6 ≤ n) (hnm : n ≤ m) : tail m ≤ tail n := by
  have hm : 6 ≤ m := hn.trans hnm
  have hi : 1/m ≤ 1/n := one_div_le_one_div_of_le (by linarith) hnm
  have h4i : 4/m ≤ 4/n := by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)
  have hp : 1/n ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) hn
  have hp1 : 0 ≤ n-1/n := by linarith
  have hp2 : 0 ≤ n-4/n := by rw [div_eq_mul_one_div]; linarith
  have hq1 : 0 ≤ m-1/m := by linarith
  have hq2 : 0 ≤ m-4/m := by rw [div_eq_mul_one_div] at *; linarith
  unfold tail
  apply div_le_div_of_nonneg_left (by norm_num) (denom_pos hn)
  have ha := mul_le_mul (show n-1/n ≤ m-1/m by linarith) (show n-4/n ≤ m-4/m by linarith) hp2 hq1
  have hp12 : 0 ≤ (m-1/m)*(m-4/m) := mul_nonneg hq1 hq2
  have hb := mul_le_mul ha (show n-3 ≤ m-3 by linarith) (by linarith : 0 ≤ n-3) hp12
  exact mul_le_mul hb (show n-4 ≤ m-4 by linarith) (by linarith : 0 ≤ n-4)
    (mul_nonneg hp12 (by linarith))

theorem table_bounds (D : ℕ) (hD : validDim D) :
    0 < aRatio D ∧ 1/133 ≤ bRatio D ∧ 0 < lower D ∧
    6 ≤ cutoff D+1 ∧ tail (cutoff D+1) < lower D := by
  obtain ⟨h4,h10⟩ := hD
  interval_cases D <;> norm_num [aRatio,bRatio,lower,cutoff,tail]

/-- Coefficients in the exact normalized Gegenbauer basis of the source
residues. These properties isolate the WWZ inputs from Yang's argument. -/
abbrev Coeff := ℕ → ℕ → ℕ → ℝ

def BasePositive (g : Coeff) : Prop := ∀ γ N l, γ ≤ 2 → 0 ≤ g γ N l
def InactiveZero (g : Coeff) : Prop := ∀ N l, ¬active N l → g 2 N l = 0
def Saturates (D : ℕ) (g : Coeff) : Prop :=
  0 < g 0 5 0 ∧ g 1 5 0 = aRatio D*g 0 5 0 ∧ g 2 5 0 = bRatio D*g 0 5 0
def FiniteGap (D : ℕ) (g : Coeff) : Prop :=
  ∀ N l, active N l → N ≤ cutoff D → (N,l) ≠ (5,0) →
    0 < g 0 N l ∧ g 2 N l < lower D*g 0 N l
/-- Derived from Eq. (35) at D=10 via central differences and dimension reduction,
not yet independently verified by this definition. -/
def TailInput (g : Coeff) : Prop := ∀ N l, 6 ≤ N → g 2 N l ≤ tail N*g 0 N l

def typeI (g : Coeff) (W0 W2 ε : ℝ) (N l : ℕ) : ℝ :=
  (g 0 N l-ε*g 2 N l)/(1-ε*W2/W0)
def typeII (g : Coeff) (lam kap ε : ℝ) (N l : ℕ) : ℝ :=
  (1-kap*ε)*g 0 N l+lam*ε*g 1 N l-ε*g 2 N l

theorem compare_nonmax (D : ℕ) (g : Coeff) (hD : validDim D)
    (hpos : BasePositive g) (hz : InactiveZero g) (hf : FiniteGap D g)
    (ht : TailInput g) {N l : ℕ} (hne : (N,l) ≠ (5,0)) :
    g 2 N l ≤ lower D*g 0 N l := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  by_cases hA : active N l
  · by_cases hN : N ≤ cutoff D
    · exact (hf N l hA hN hne).2.le
    · have hCN : cutoff D+1 ≤ N := by omega
      have h6 : 6 ≤ N := by omega
      have htail : tail N ≤ lower D := by
        apply le_trans (tail_antitone (n:=((cutoff D+1:ℕ):ℝ)) (m:=N)
          (by exact_mod_cast hC) (by exact_mod_cast hCN))
        exact_mod_cast hT.le
      exact (ht N l h6).trans (mul_le_mul_of_nonneg_right htail (hpos 0 N l (by decide)))
  · rw [hz N l hA]
    exact mul_nonneg hL.le (hpos 0 N l (by decide))

theorem endpoints_typeI (D : ℕ) (g : Coeff) (hD : validDim D)
    (hpos : BasePositive g) (hz : InactiveZero g) (hf : FiniteGap D g)
    (ht : TailInput g) (hs : Saturates D g)
    (W0 W2 ε : ℝ) (hW0 : 1 < W0) (hW2 : W2 < 1/1000)
    (he : 0 ≤ ε) (hdefined : 1-ε*W2/W0 ≠ 0)
    (hfirst : 0 < g 0 1 0) :
    (∀ N l, 0 ≤ typeI g W0 W2 ε N l) ↔ ε ≤ 1/bRatio D := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  have hb0 : 0 < bRatio D := by linarith
  have hmax : ∀ N l, g 2 N l ≤ bRatio D*g 0 N l := by
    intro N l
    by_cases h : (N,l)=(5,0)
    · injection h with hh1 hh2
      subst N; subst l
      exact hs.2.2.le
    · apply (compare_nonmax D g hD hpos hz hf ht h).trans
      apply mul_le_mul_of_nonneg_right _ (hpos _ _ _ (by decide))
      unfold lower
      linarith
  constructor
  · intro hall
    by_contra! hbad
    by_cases hd : 0 < 1-ε*W2/W0
    · have h := hall 5 0
      have hneg : g 0 5 0-ε*g 2 5 0 < 0 := by
        rw [hs.2.2]
        have he' : 1 < ε*bRatio D := (div_lt_iff₀ hb0).mp hbad
        nlinarith [mul_pos (sub_pos.mpr he') hs.1]
      exact (not_lt_of_ge h) (div_neg_of_neg_of_pos hneg hd)
    · have hnot : 1-ε*W2/W0 < 0 := lt_of_le_of_ne (le_of_not_gt hd) hdefined
      have hz' := hz 1 0 (by norm_num [active])
      have h := hall 1 0
      unfold typeI at h
      rw [hz',mul_zero,sub_zero] at h
      exact (not_lt_of_ge h) (div_neg_of_pos_of_neg hfirst hnot)
  · intro hε N l
    have hbε := (le_div_iff₀ hb0).mp hε
    have h100 : ε ≤ 133 := by nlinarith [mul_nonneg he (sub_nonneg.mpr hb)]
    have hd : 0 < 1-ε*W2/W0 := by
      have hz0 : 0 < W0 := by linarith
      have hbound : ε*W2 ≤ 133/1000 := by
        calc
          ε*W2 ≤ ε*(1/1000) := mul_le_mul_of_nonneg_left hW2.le he
          _ ≤ _ := by linarith
      apply sub_pos.mpr
      apply (div_lt_iff₀ hz0).mpr
      linarith
    unfold typeI
    apply div_nonneg _ hd.le
    apply sub_nonneg.mpr
    calc
      ε*g 2 N l ≤ ε*(bRatio D*g 0 N l) := mul_le_mul_of_nonneg_left (hmax _ _) he
      _ ≤ g 0 N l := by
        rw [←mul_assoc]
        exact (mul_le_mul_of_nonneg_right hbε (hpos _ _ _ (by decide))).trans_eq (one_mul _)

theorem endpoints_typeII (D : ℕ) (g : Coeff) (hD : validDim D)
    (hpos : BasePositive g) (hz : InactiveZero g) (hf : FiniteGap D g)
    (ht : TailInput g) (hs : Saturates D g)
    (lam kap ε : ℝ) (hl : 0 < lam) (hl' : lam < 3/1000)
    (hk : 0 < kap) (he : 0 ≤ ε) :
    (∀ N l, 0 ≤ typeII g lam kap ε N l) ↔
      ε ≤ 1/(kap+bRatio D-lam*aRatio D) := by
  obtain ⟨ha,hb,hL,hC,hT⟩ := table_bounds D hD
  have hden : 0 < kap+bRatio D-lam*aRatio D := by
    unfold lower at hL
    nlinarith [mul_pos (sub_pos.mpr hl') ha]
  constructor
  · intro hall
    have h := hall 5 0
    unfold typeII at h
    rw [hs.2.1,hs.2.2] at h
    apply (le_div_iff₀ hden).mpr
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) hs.1]
  · intro hε N l
    have hε' := (le_div_iff₀ hden).mp hε
    by_cases h : (N,l)=(5,0)
    · injection h with h1 h2
      subst N; subst l
      unfold typeII
      rw [hs.2.1,hs.2.2]
      have e : (1-kap*ε)*g 0 5 0+lam*ε*(aRatio D*g 0 5 0)-ε*(bRatio D*g 0 5 0)
          = (1-ε*(kap+bRatio D-lam*aRatio D))*g 0 5 0 := by ring
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr hε') hs.1.le
    · have hc := compare_nonmax D g hD hpos hz hf ht h
      have hden' : kap+lower D ≤ kap+bRatio D-lam*aRatio D := by
        unfold lower
        nlinarith [mul_pos (sub_pos.mpr hl') ha]
      have hh : ε*(kap+lower D) ≤ 1 := (mul_le_mul_of_nonneg_left hden' he).trans hε'
      have hg0 := hpos 0 N l (by decide)
      have hg1 := hpos 1 N l (by decide)
      have hcomp : ε*g 2 N l ≤ ε*(lower D*g 0 N l) := mul_le_mul_of_nonneg_left hc he
      have hmain : 0 ≤ (1-ε*(kap+lower D))*g 0 N l := mul_nonneg (sub_nonneg.mpr hh) hg0
      have hplus : 0 ≤ lam*ε*g 1 N l := mul_nonneg (mul_nonneg hl.le he) hg1
      unfold typeII
      nlinarith

#print axioms endpoints_typeI
#print axioms endpoints_typeII
end
end VenezianoEndpoints
