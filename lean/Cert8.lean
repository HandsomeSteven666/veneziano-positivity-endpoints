import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate8 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 28) : checkLevel 8 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate8
end VenezianoEndpoints
