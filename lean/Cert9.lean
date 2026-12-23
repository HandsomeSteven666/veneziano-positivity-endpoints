import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate9 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 23) : checkLevel 9 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate9
end VenezianoEndpoints
