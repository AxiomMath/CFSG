module

public import CFSG.ClassicalInvolution.RouteD.LocalLift
import CFSG.ClassicalInvolution.ModelFacts.OddCover.Standard

namespace CFSG.ClassicalInvolution.RouteD.NonClassical
open scoped commutatorElement
variable {p : ℕ} {f : ℕ} [Fact p.Prime]

public theorem oddCoverSL3 (hq : 5 ≤ p ^ f) : OddCoverSL3 (GaloisField p f) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hq
  exact CFSG.ClassicalInvolution.ModelFacts.OddCover.noCover_odd_sl3.{0}
    (GaloisField.card p f hf) hq

end CFSG.ClassicalInvolution.RouteD.NonClassical
