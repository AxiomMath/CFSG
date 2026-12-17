module

public import CFSG.Literature.GL52Group
import CFSG.Open.LocalVocabulary

public section

namespace CFSG.Literature.GL52

open CFSG

variable {G : Type*} [Group G] (φ : G ≃* G)

theorem map_zpowers_equiv (x : G) :
    (Subgroup.zpowers x).map φ.toMonoidHom = Subgroup.zpowers (φ x) :=
  MonoidHom.map_zpowers _ x

theorem map_bot_equiv : (⊥ : Subgroup G).map φ.toMonoidHom = ⊥ := Subgroup.map_bot _

@[expose] noncomputable def equivMap (H : Subgroup G) : H ≃* H.map φ.toMonoidHom :=
  H.equivMapOfInjective _ φ.injective

end CFSG.Literature.GL52
