module

public import CFSG.Quasithin.EmptyFaithful.S151NotFF
public import CFSG.Quasithin.Background.F1Models
public import CFSG.Quasithin.EmptyFaithful.S152Defs
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique

@[expose] def Input152Kernel : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T Mc M : Subgroup G), Setting152 T Mc M →
    ∀ H : Subgroup G, IsHStar T M H → IsSylowTwoOf T H →
      Concl319 T M (V154 T Mc M) H True →
      Nonempty (OTwoQuot H ≃* Equiv.Perm (Fin 3) ≀ᵣ Multiplicative (ZMod 2)) →
        H ⊓ Subgroup.centralizer (conjClosure (V154 T Mc M) H : Set G) ≤ pCoreOf 2 H

@[expose] def Input152Transvection : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T Mc M : Subgroup G), Setting152 T Mc M →
    ∀ H : Subgroup G, IsHStar T M H → IsSylowTwoOf T H →
      Concl319 T M (V154 T Mc M) H True →
      Nonempty (OTwoQuot H ≃* Equiv.Perm (Fin 3) ≀ᵣ Multiplicative (ZMod 2)) →
        ∀ X : Subgroup G, X ≤ H → IsElemAbelian 2 X →
          (Subgroup.centralizer (X : Set G)).relIndex (conjClosure (V154 T Mc M) H) ≤ 8 →
            (pCoreOf 2 H).relIndex X ≤ 2

namespace S152Fin

variable {G : Type} [Group G] [Finite G]

end S152Fin

end CFSG.Quasithin
