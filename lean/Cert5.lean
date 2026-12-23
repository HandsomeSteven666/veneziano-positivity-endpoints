import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate5 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 47) : checkLevel 5 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate5
end VenezianoEndpoints
