module

public import CFSG.Quasithin.EmptyFaithful.S153LKsA2
public import CFSG.Quasithin.EmptyFaithful.S153LKsDef
import CFSG.Quasithin.EmptyFaithful.LRed3FourA
import CFSG.Quasithin.EmptyFaithful.S153LKsA

namespace CFSG.Quasithin.S153L

public theorem ksb_ord_of_simple_surj {L Γ : Type} [Group L]
    [Finite L] [Group Γ] (hq : CFSG.IsQuasisimple L) (hK : KsCover L) (hΓ : IsSimpleGroup Γ)
    (π : Γ →* L) (hπ : Function.Surjective π) : KsOrd (Nat.card Γ) := by
  obtain ⟨e⟩ := lred3_cq_simple hq hΓ π hπ
  exact ksb_ord_of_cq hK e

end CFSG.Quasithin.S153L

namespace CFSG.Quasithin.S153L

public theorem ksb_ord_of_isHat {L Γ₀ S : Type} [Group L]
    [Finite L] [Group Γ₀] [Group S] (hq : CFSG.IsQuasisimple L) (hK : KsCover L)
    (hhat : IsHat Γ₀ S) (π : Γ₀ →* L) (hπ : Function.Surjective π) : KsOrd (Nat.card S) := by
  obtain ⟨e⟩ := lred3_cq_of_quasisimple hhat.1 hq π hπ
  obtain ⟨f⟩ := hhat.2.2
  exact ksb_ord_of_cq hK (e.symm.trans f)

end CFSG.Quasithin.S153L
