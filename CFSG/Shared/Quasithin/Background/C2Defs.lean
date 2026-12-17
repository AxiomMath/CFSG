module

public import CFSG.Quasithin.Background.C2Defs
public import CFSG.Quasithin.Background.F1Models

namespace CFSG.Quasithin.He16
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_preimageModTwoCore {H : Subgroup G} {P : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)} {x : G} :
    x ∈ preimageModTwoCore H P ↔
      ∃ hx : x ∈ H, (QuotientGroup.mk (⟨x, hx⟩ : ↥H) : ↥H ⧸ CFSG.pCore 2 ↥H) ∈ P := by
  unfold preimageModTwoCore
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨⟨x, hx⟩, hmem, rfl⟩

end CFSG.Quasithin.He16

namespace CFSG.Quasithin.H13.Sec1211Nq
variable {G : Type} [Group G]

public theorem mem_oTwoZIn {L : Subgroup G} {x : G} :
    x ∈ oTwoZIn L ↔ ∃ hx : x ∈ L,
      (QuotientGroup.mk ⟨x, hx⟩ : ↥L ⧸ CFSG.pCore 2 ↥L) ∈
        Subgroup.center (↥L ⧸ CFSG.pCore 2 ↥L) := by
  unfold oTwoZIn preimageModTwoCore
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp h
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact Subgroup.mem_map.mpr ⟨⟨x, hx⟩, h, rfl⟩

end CFSG.Quasithin.H13.Sec1211Nq

namespace CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem isSolvable_oTwoFIn (H : Subgroup G) : Group.IsSolvable ↥(oTwoFIn H) := by
  set π : ↥H →* ↥H ⧸ CFSG.pCore 2 ↥H := QuotientGroup.mk' (CFSG.pCore 2 ↥H) with hπ
  set F := CFSG.fittingSubgroup (↥H ⧸ CFSG.pCore 2 ↥H) with hF
  set P : Subgroup ↥H := F.comap π with hP
  have hKP : CFSG.pCore 2 ↥H ≤ P := fun k hk => by
    show π k ∈ F
    rw [hπ, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk]
    exact F.one_mem
  have hp : IsPGroup 2 (CFSG.pCore 2 ↥H) := CFSG.pCore_isPGroup (G := ↥H) (p := 2)
  have hKn : Group.IsNilpotent ↥(CFSG.pCore 2 ↥H) := hp.isNilpotent
  have hFn : Group.IsNilpotent ↥F := inferInstance
  have hKs : Group.IsSolvable ↥(CFSG.pCore 2 ↥H) := inferInstance
  have hFs : Group.IsSolvable ↥F := inferInstance
  let f : ↥(CFSG.pCore 2 ↥H) →* ↥P := Subgroup.inclusion hKP
  let g : ↥P →* ↥F := (π.comp P.subtype).codRestrict F (fun x => x.2)
  have hker : g.ker ≤ f.range := by
    intro x hx
    have h1 : π (x : ↥H) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have h2 : (x : ↥H) ∈ CFSG.pCore 2 ↥H := (QuotientGroup.eq_one_iff _).mp h1
    exact ⟨⟨x, h2⟩, rfl⟩
  have hPs : Group.IsSolvable ↥P := Group.isSolvable_of_ker_le_range f g hker
  have hsurj : Function.Surjective (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).toMonoidHom :=
    (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).surjective
  exact Group.isSolvable_of_surjective hsurj

end CFSG.Quasithin
