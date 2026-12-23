import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate6 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 40) : checkLevel 6 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate6
end VenezianoEndpoints
