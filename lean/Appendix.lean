import Endpoints
import Mathlib.Data.Real.Sqrt

namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0

def C1 (L l : ℝ) : ℝ := (l^2+3*l-8*L+8)/(6*L*(2*L+2*l+7))
def C2 (L l : ℝ) : ℝ := (l^2+11*l+8*L+14)/(6*(L-1)*(2*L+2*l+5))
def C3 (L l : ℝ) : ℝ := (l^2+13*l+12*L+16)/(45*L*(2*L+2*l+7))+C1 L l*C2 L l

/-- Direct algebraic inequalities (WWZ Eq.84), proved as positive
polynomial numerators after L=a+3, l=b. -/
theorem appendix_C_bounds (L l : ℝ) (hL : 3 ≤ L) (hl : 0 ≤ l) :
    1/(36*L)<C3 L l ∧ (C1 L l)^2<C3 L l ∧ C2 L l<40*C3 L l := by
  let a := L-3
  let b := l
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := hl
  have hLa : L=a+3 := by dsimp [a]; ring
  have hlb : l=b := rfl
  rw [hLa,hlb]
  clear hLa hlb hL hl
  have H1 : (a+3:ℝ) ≠ 0 := by positivity
  have H2 : (a+2:ℝ) ≠ 0 := by positivity
  have H3 : (2*a+2*b+11:ℝ) ≠ 0 := by positivity
  have H4 : (2*a+2*b+13:ℝ) ≠ 0 := by positivity
  have e1 : C3 (a+3) b-1/(36*(a+3)) = (76*a^3 + 8*a^2*b^2 + 160*a^2*b + 536*a^2 + 8*a*b^3 + 144*a*b^2 + 748*a*b + 821*a + 5*b^4 + 86*b^3 + 531*b^2 + 1186*b + 106) / (180*(a + 2)*(a + 3)*(2*a + 2*b + 11)*(2*a + 2*b + 13)) := by
    unfold C3 C2 C1
    have e1 : 2*(a+3)+2*b+7=2*a+2*b+13 := by ring
    have e2 : 2*(a+3)+2*b+5=2*a+2*b+11 := by ring
    have e3 : a+3-1=a+2 := by ring
    rw [e1,e2,e3]
    field_simp [H1,H2,H3,H4]
    <;> ring
  have p1 : 0 < C3 (a+3) b-1/(36*(a+3)) := by
    rw [e1]
    positivity
  have e2 : C3 (a+3) b-(C1 (a+3) b)^2 = (192*a^5 + 16*a^4*b^2 + 592*a^4*b + 2816*a^4 + 32*a^3*b^3 + 1040*a^3*b^2 + 7984*a^3*b + 15920*a^3 + 16*a^2*b^4 + 800*a^2*b^3 + 9816*a^2*b^2 + 41072*a^2*b + 44400*a^2 + 180*a*b^4 + 4172*a*b^3 + 32390*a*b^2 + 93274*a*b + 60448*a + 10*b^5 + 481*b^4 + 6580*b^3 + 36715*b^2 + 79630*b + 31744) / (180*(a + 2)*(a + 3)^2*(2*a + 2*b + 11)*(2*a + 2*b + 13)^2) := by
    unfold C3 C2 C1
    have e1 : 2*(a+3)+2*b+7=2*a+2*b+13 := by ring
    have e2 : 2*(a+3)+2*b+5=2*a+2*b+11 := by ring
    have e3 : a+3-1=a+2 := by ring
    rw [e1,e2,e3]
    field_simp [H1,H2,H3,H4]
    <;> ring
  have p2 : 0 < C3 (a+3) b-(C1 (a+3) b)^2 := by
    rw [e2]
    positivity
  have e3 : 40*C3 (a+3) b-C2 (a+3) b = (336*a^3 + 26*a^2*b^2 + 686*a^2*b + 2580*a^2 + 26*a*b^3 + 533*a*b^2 + 3273*a*b + 4962*a + 20*b^4 + 326*b^3 + 1969*b^2 + 4693*b + 1698) / (18*(a + 2)*(a + 3)*(2*a + 2*b + 11)*(2*a + 2*b + 13)) := by
    unfold C3 C2 C1
    have e1 : 2*(a+3)+2*b+7=2*a+2*b+13 := by ring
    have e2 : 2*(a+3)+2*b+5=2*a+2*b+11 := by ring
    have e3 : a+3-1=a+2 := by ring
    rw [e1,e2,e3]
    field_simp [H1,H2,H3,H4]
    <;> ring
  have p3 : 0 < 40*C3 (a+3) b-C2 (a+3) b := by
    rw [e3]
    positivity
  exact ⟨sub_pos.mp p1,sub_pos.mp p2,sub_pos.mp p3⟩

#print axioms appendix_C_bounds
end
end VenezianoEndpoints
