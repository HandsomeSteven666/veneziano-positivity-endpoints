import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate10 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 14) : checkLevel 10 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate10
end VenezianoEndpoints
