import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate7 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 34) : checkLevel 7 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate7
end VenezianoEndpoints
