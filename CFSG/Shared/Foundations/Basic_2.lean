module

public import CFSG.Foundations.Basic
public import CFSG.Quasithin.Background.GoldschmidtTDE68Bar

namespace CFSG.Quasithin.E6.E68Proof
variable {G : Type} [Group G] {L : Subgroup G}

public theorem center_qbar_eq_bot (hq : CFSG.IsQuasisimple ↥L) : Subgroup.center (Bar.Qbar L) = ⊥ := by
  rcases hq.2.1.eq_bot_or_eq_top_of_normal (Subgroup.center (Bar.Qbar L)) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hq.2.2
    exact hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top a) b).symm

end CFSG.Quasithin.E6.E68Proof
