module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
import CFSG.Quasithin.Background.C1GNBlockLemmas

namespace CFSG.ASVolI

open CFSG.Quasithin in
open CFSG.QuasithinUnique in
public theorem burnsideC5h_c53_three_dvd {G : Type} [Group G] {X L : Subgroup G}
    (h : IsChi0Block X L) : 3 ∣ Nat.card L :=
  C1GN.three_dvd_card_of_isChiBlock ⟨h.1, by
    rcases h.2 with hl | h3 | h5
    · exact Or.inl hl
    · exact Or.inr ⟨3, by decide, le_rfl, h3⟩
    · exact Or.inr ⟨5, by decide, by norm_num, h5⟩⟩

end CFSG.ASVolI
