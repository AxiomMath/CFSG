module

public import CFSG.Quasithin.Background.A3ComponentsCore
public import CFSG.Quasithin.Background.B2FactorizationBridge
import CFSG.Quasithin.Background.A3ComponentsQuotient

namespace CFSG.Quasithin.E2
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cjSub_mem_cComp {H K : Subgroup G} (hK : K ∈ cComp H) {h : G} (hh : h ∈ H) :
    cjSub h K ∈ cComp H := by
  have h1 := cComp_map_mulEquiv (MulAut.conj h) hK
  have h2 : cjSub h H = H := B2F.mem_normalizer_iff_cjSub_eq.mp (Subgroup.le_normalizer hh)
  rw [show H.map (MulAut.conj h).toMonoidHom = cjSub h H from rfl, h2] at h1
  exact h1

end CFSG.Quasithin.E2
