import Compute
open VenezianoEndpoints
namespace VenezianoEndpoints
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certificate4 (N : ℕ) (hN : 5 ≤ N) (hc : N ≤ 56) : checkLevel 4 N = true := by
  interval_cases N <;> decide +kernel
#print axioms certificate4
end VenezianoEndpoints
