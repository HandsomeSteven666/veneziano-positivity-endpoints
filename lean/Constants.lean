import Endpoints
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def W0 (z4 : ℝ) := 7/4*z4
def W1 (z2 z4 : ℝ) := 85/24-z2-W0 z4
def W2 (z2 z4 : ℝ) := 5/32*z2+7/32*z4-204779/414720
def A1 (z3 : ℝ) := 29/24-z3
def A2 (z3 : ℝ) := z3/8-2077/13824
def normDen (z2 z3 z4 : ℝ) := A1 z3-W1 z2 z4*z3/W0 z4
def normNum (z2 z3 z4 : ℝ) := A2 z3-W2 z2 z4*z3/W0 z4
def lambda (z2 z3 z4 : ℝ) := normNum z2 z3 z4/normDen z2 z3 z4
def kappa (z2 z3 z4 : ℝ) := (lambda z2 z3 z4*W1 z2 z4-W2 z2 z4)/W0 z4

/-- Rational enclosures of the three zeta values, weaker than the source
certificate's intervals. Establishing these for actual zeta values is a
separate analytic input, not assumed as an axiom. -/
def ZetaBox (z2 z3 z4 : ℝ) : Prop :=
    1.64493406 ≤ z2 ∧ z2 ≤ 1.64493407 ∧
    1.20205689 ≤ z3 ∧ z3 ≤ 1.20205692 ∧
    1.08232323 ≤ z4 ∧ z4 ≤ 1.08232324

theorem normalization_bounds (z2 z3 z4 : ℝ) (h : ZetaBox z2 z3 z4) :
    1 < W0 z4 ∧ W2 z2 z4 < 1/1000 ∧
    0 < normDen z2 z3 z4 ∧ 0 < lambda z2 z3 z4 ∧
    lambda z2 z3 z4 < 3/1000 ∧ 0 < kappa z2 z3 z4 := by
  obtain ⟨h2lo,h2hi,h3lo,h3hi,h4lo,h4hi⟩ := h
  have w0lo : 1.89 < W0 z4 := by unfold W0; linarith
  have w0hi : W0 z4 < 1.9 := by unfold W0; linarith
  have w1lo : 0.0026 < W1 z2 z4 := by unfold W1 W0; linarith
  have w1hi : W1 z2 z4 < 0.0027 := by unfold W1 W0; linarith
  have w2lo : 0.000002 < W2 z2 z4 := by unfold W2; linarith
  have w2hi : W2 z2 z4 < 0.000003 := by unfold W2; linarith
  have a1lo : 0.0062 < A1 z3 := by unfold A1; linarith
  have a1hi : A1 z3 < 0.0063 := by unfold A1; linarith
  have a2lo : 0.000011 < A2 z3 := by unfold A2; linarith
  have a2hi : A2 z3 < 0.000012 := by unfold A2; linarith
  have z3lo : 1.2 < z3 := by linarith
  have z3hi : z3 < 1.21 := by linarith
  have z3pos : 0 < z3 := by linarith
  have w0pos : 0 < W0 z4 := by linarith
  have w1pos : 0 < W1 z2 z4 := by linarith
  have w2pos : 0 < W2 z2 z4 := by linarith
  have v2lo : 0 < W2 z2 z4*z3/W0 z4 := by positivity
  have v2hi : W2 z2 z4*z3/W0 z4 < 0.000002 := by
    apply (div_lt_iff₀ w0pos).2
    have h := mul_lt_mul w2hi z3hi.le z3pos (by norm_num : (0:ℝ) ≤ 0.000003)
    linarith
  have v1lo : 0.0016 < W1 z2 z4*z3/W0 z4 := by
    apply (lt_div_iff₀ w0pos).2
    have h := mul_lt_mul w1lo z3lo.le (by norm_num : (0:ℝ)<1.2) w1pos.le
    linarith
  have v1hi : W1 z2 z4*z3/W0 z4 < 0.0018 := by
    apply (div_lt_iff₀ w0pos).2
    have h := mul_lt_mul w1hi z3hi.le z3pos (by norm_num : (0:ℝ) ≤ 0.0027)
    linarith
  have hlo : 0.0044 < normDen z2 z3 z4 := by unfold normDen; linarith
  have hhi : normDen z2 z3 z4 < 0.0047 := by unfold normDen; linarith
  have nlo : 0.000009 < normNum z2 z3 z4 := by unfold normNum; linarith
  have nhi : normNum z2 z3 z4 < 0.000012 := by unfold normNum; linarith
  have hdpos : 0 < normDen z2 z3 z4 := by linarith
  have llo : 0.0019 < lambda z2 z3 z4 := by
    unfold lambda
    apply (lt_div_iff₀ hdpos).2
    linarith
  have lhi : lambda z2 z3 z4 < 3/1000 := by
    unfold lambda
    apply (div_lt_iff₀ hdpos).2
    linarith
  have kl : 0 < kappa z2 z3 z4 := by
    unfold kappa
    apply div_pos _ w0pos
    have hp := mul_lt_mul llo w1lo.le (by norm_num : (0:ℝ)<0.0026)
      (by linarith : 0 ≤ lambda z2 z3 z4)
    linarith
  exact ⟨by linarith,by linarith,hdpos,by linarith,lhi,kl⟩

#print axioms normalization_bounds
end
end VenezianoEndpoints
