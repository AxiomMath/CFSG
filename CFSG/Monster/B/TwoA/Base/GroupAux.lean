module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

public section

namespace CFSG.Monster.B.TwoA

@[expose] def comapRestrict {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup H) :
    K.comap f →* K where
  toFun g := ⟨f g.1, g.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)

theorem comapRestrict_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) (K : Subgroup H) : Function.Surjective (comapRestrict f K) := by
  intro k
  obtain ⟨g, hg⟩ := hf k
  exact ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact k.2⟩, Subtype.ext hg⟩

theorem ker_comapRestrict {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup H) :
    (comapRestrict f K).ker = f.ker.subgroupOf (K.comap f) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← Subtype.coe_inj]
  exact Iff.rfl

theorem ker_eq_pCore_of_surjective {G H : Type*} [Group G] [Group H] {p : ℕ} {φ : G →* H}
    (hφ : Function.Surjective φ) (hker : IsPGroup p φ.ker) (hH : CFSG.pCore p H = ⊥) :
    φ.ker = CFSG.pCore p G := by
  apply le_antisymm (Quasithin.SteinbergCC.le_pCore_of_normal_of_isPGroup φ.normal_ker hker)
  have hn : ((CFSG.pCore p G).map φ).Normal :=
    Subgroup.Normal.map CFSG.pCore_normal φ hφ
  have hp : IsPGroup p ((CFSG.pCore p G).map φ) := CFSG.pCore_isPGroup.map φ
  have hmap : (CFSG.pCore p G).map φ = ⊥ :=
    eq_bot_iff.2 ((Quasithin.SteinbergCC.le_pCore_of_normal_of_isPGroup hn hp).trans hH.le)
  rw [← Subgroup.map_eq_bot_iff]
  exact hmap

end CFSG.Monster.B.TwoA
