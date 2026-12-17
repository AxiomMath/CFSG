module

public import CFSG.Quasithin.Vol2.Ch6StatementsSec2
import CFSG.Quasithin.Vol2.Ch6Sec1Lem10

namespace CFSG.Quasithin.H13.GM22
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {M : Subgroup G} {L : Subgroup G} {V : Subgroup G} (h : Hyp6Sec2 G T M L V)

include h in
public theorem _root_.CFSG.Quasithin.H13.Hyp6Sec2.card_ZS_four : Nat.card (ch6ZS T L V) = 4 := by
  have := h.toHyp611Nat.card_ZS
  simpa using this

end CFSG.Quasithin.H13.GM22
