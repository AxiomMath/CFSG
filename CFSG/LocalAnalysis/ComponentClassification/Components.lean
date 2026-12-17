module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.Defs
public import CFSG.Open.OrderForm
public import CFSG.LocalAnalysis.ComponentClassification.Helpers
public import CFSG.LocalAnalysis.ComponentClassification.OddCore
public import CFSG.Assembly.Subnormal

public section

open CFSG.Open

namespace CFSG.ComponentClassification.Components

theorem perfect_subnormal_lift {G H : Type*} [Group G] [Finite G] [Group H]
    (quotient : G →* H) (hsurjective : Function.Surjective quotient)
    (component : Subgroup H) (hsubnormal : component.IsSubnormal)
    [Group.IsPerfect component] :
    ∃ lift : Subgroup G, IsSubnormal lift ⊤ ∧ lift.map quotient = component ∧
      commutator lift = ⊤ ∧
      ∀ smaller : Subgroup G, smaller ≤ lift → IsSubnormal smaller ⊤ →
        smaller.map quotient = component → smaller = lift := by
  have hpreimage : (component.comap quotient).IsSubnormal ∧
      (component.comap quotient).map quotient = component :=
    ⟨hsubnormal.comap quotient,
      Subgroup.map_comap_eq_self_of_surjective hsurjective component⟩
  obtain ⟨lift, _, hminimal⟩ := Finite.exists_le_minimal
    (p := fun lift : Subgroup G => lift.IsSubnormal ∧ lift.map quotient = component)
    hpreimage
  have hproperties := hminimal.prop
  have hderivedNormal : (⁅lift, lift⁆.subgroupOf lift).Normal := by
    have hsup : lift ⊔ lift = lift := le_antisymm (sup_le le_rfl le_rfl) le_sup_left
    have hnormal :=
      (inferInstance : (⁅lift, lift⁆.subgroupOf (lift ⊔ lift)).Normal)
    rw [hsup] at hnormal
    exact hnormal
  have hderivedSubnormal : ⁅lift, lift⁆.IsSubnormal :=
    Subgroup.IsSubnormal.step ⁅lift, lift⁆ lift
      (by simpa only [sup_idem] using Subgroup.commutator_le_sup lift lift)
      hproperties.1 hderivedNormal
  have hderivedMap : ⁅lift, lift⁆.map quotient = component := by
    rw [Subgroup.map_commutator, hproperties.2]
    exact Subgroup.commutator_eq_self
  have hperfect : Group.IsPerfect lift := by
    apply Subgroup.isPerfect_iff.mpr
    exact ((minimal_iff.mp hminimal).2 ⟨hderivedSubnormal, hderivedMap⟩
      (by simpa only [sup_idem] using Subgroup.commutator_le_sup lift lift)).symm
  refine ⟨lift, IsSubnormal.of_mathlib hproperties.1, hproperties.2,
    hperfect.commutator_eq_top, ?_⟩
  intro smaller hle hsubnormal hmap
  exact ((minimal_iff.mp hminimal).2
    ⟨IsSubnormal.mathlib hsubnormal Subgroup.IsSubnormal.top, hmap⟩ hle).symm

theorem oddCore_restriction_kernel {G : Type*} [Group G] [Finite G]
    (subgroup : Subgroup G) (hsubnormal : IsSubnormal subgroup ⊤) :
    ((QuotientGroup.mk' (componentClassificationOddCore G)).domRestrict subgroup).ker =
      componentClassificationOddCore subgroup := by
  rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
  exact (OddCore.subnormal_intersection subgroup hsubnormal).symm

noncomputable def oddCore_image_equiv {G : Type*} [Group G] [Finite G]
    (subgroup : Subgroup G) (hsubnormal : IsSubnormal subgroup ⊤) :
    (subgroup ⧸ componentClassificationOddCore subgroup) ≃*
      subgroup.map (QuotientGroup.mk' (componentClassificationOddCore G)) := by
  let quotient := QuotientGroup.mk' (componentClassificationOddCore G)
  let image := subgroup.map quotient
  let restriction : subgroup →* image :=
    (quotient.domRestrict subgroup).codRestrict image
      fun element => Subgroup.mem_map_of_mem quotient element.property
  have hsurjective : Function.Surjective restriction := by
    intro element
    obtain ⟨lift, hmem, hlift⟩ := Subgroup.mem_map.mp element.property
    exact ⟨⟨lift, hmem⟩, Subtype.ext hlift⟩
  have hkernel : restriction.ker = componentClassificationOddCore subgroup := by
    ext element
    change restriction element = 1 ↔ element ∈ componentClassificationOddCore subgroup
    rw [← oddCore_restriction_kernel subgroup hsubnormal]
    change restriction element = 1 ↔ quotient element.val = 1
    exact ⟨fun hone => congrArg Subtype.val hone, fun hone => Subtype.ext hone⟩
  exact QuotientGroup.liftEquiv (componentClassificationOddCore subgroup)
    hsurjective hkernel.symm

theorem quotient_component_iff {G : Type*} [Group G] [Finite G]
    (subgroup : Subgroup G) (hsubnormal : IsSubnormal subgroup ⊤) :
    IsComponentOf (subgroup.map (QuotientGroup.mk' (componentClassificationOddCore G))) ⊤ ↔
      IsQuasisimple (subgroup ⧸ componentClassificationOddCore subgroup) := by
  let quotient := QuotientGroup.mk' (componentClassificationOddCore G)
  let equivalence := oddCore_image_equiv subgroup hsubnormal
  constructor
  · intro hcomponent
    exact Open.IsQuasisimple.of_mulEquiv equivalence hcomponent.2.2
  · intro hquasisimple
    refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv equivalence.symm hquasisimple⟩
    apply IsSubnormal.of_mathlib
    exact (IsSubnormal.mathlib hsubnormal Subgroup.IsSubnormal.top).map
      (QuotientGroup.mk'_surjective (componentClassificationOddCore G))

theorem perfect_lift_of_component {G : Type*} [Group G] [Finite G]
    (component : Subgroup (G ⧸ componentClassificationOddCore G))
    (hcomponent : IsComponentOf component ⊤) :
    ∃ lift : Subgroup G, IsSubnormal lift ⊤ ∧
      lift.map (QuotientGroup.mk' (componentClassificationOddCore G)) = component ∧
      commutator lift = ⊤ ∧ IsQuasisimple (lift ⧸ componentClassificationOddCore lift) ∧
      ∀ smaller : Subgroup G, smaller ≤ lift → IsSubnormal smaller ⊤ →
        smaller.map (QuotientGroup.mk' (componentClassificationOddCore G)) = component →
        smaller = lift := by
  let : Group.IsPerfect component := ⟨hcomponent.2.2.1⟩
  obtain ⟨lift, hsubnormal, hmap, hperfect, hminimal⟩ := perfect_subnormal_lift
    (QuotientGroup.mk' (componentClassificationOddCore G))
    (QuotientGroup.mk'_surjective (componentClassificationOddCore G)) component
    (IsSubnormal.mathlib hcomponent.2.1 Subgroup.IsSubnormal.top)
  refine ⟨lift, hsubnormal, hmap, hperfect, ?_, hminimal⟩
  apply (quotient_component_iff lift hsubnormal).mp
  rw [hmap]
  exact hcomponent

theorem componentType_iff_perfect_local_lift (G : Type*) [Group G] [Finite G] :
    componentClassificationComponentType G ↔
      ∃ (involution : G) (_ : orderOf involution = 2)
        (lift : Subgroup (Subgroup.centralizer ({involution} : Set G))),
        IsSubnormal lift ⊤ ∧ commutator lift = ⊤ ∧
          IsQuasisimple (lift ⧸ componentClassificationOddCore lift) := by
  constructor
  · rintro ⟨involution, hinvolution, component, hcomponent⟩
    obtain ⟨lift, hsubnormal, _, hperfect, hquasisimple, _⟩ :=
      perfect_lift_of_component component hcomponent
    exact ⟨involution, hinvolution, lift, hsubnormal, hperfect, hquasisimple⟩
  · rintro ⟨involution, hinvolution, lift, hsubnormal, _, hquasisimple⟩
    exact ⟨involution, hinvolution,
      lift.map (QuotientGroup.mk' (componentClassificationOddCore
        (Subgroup.centralizer ({involution} : Set G)))),
      (quotient_component_iff lift hsubnormal).mpr hquasisimple⟩

end CFSG.ComponentClassification.Components

end

namespace CFSG.Goldschmidt.G310
open CFSG.Open
variable {M : Type*} [Group M]

public theorem _root_.CFSG.Goldschmidt.G37.open_isComponentOf_map {M' : Type*} [Group M'] (e : M ≃* M') {L K : Subgroup M}
    (hL : IsComponentOf L K) : IsComponentOf (L.map e.toMonoidHom) (K.map e.toMonoidHom) :=
  ⟨Subgroup.map_mono hL.1, LocalAnalysis.GLTheoremA.I142N.isSubnormal_map _ hL.2.1,
    Open.IsQuasisimple.of_mulEquiv
      (L.equivMapOfInjective e.toMonoidHom e.injective).symm hL.2.2⟩

end CFSG.Goldschmidt.G310

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {X : Type*} [Group X]

public theorem isComponentOf_top_map_conj {L : Subgroup X} (hL : IsComponentOf L ⊤) (c : X) :
    IsComponentOf (L.map (MulAut.conj c).toMonoidHom) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · have h := LocalAnalysis.GLTheoremA.I142N.isSubnormal_map (MulAut.conj c).toMonoidHom hL.2.1
    rwa [Subgroup.map_top_of_surjective _ (MulAut.conj c).surjective] at h
  · exact Open.IsQuasisimple.of_mulEquiv
      (Subgroup.equivMapOfInjective L _ (MulAut.conj c).injective).symm hL.2.2

end CFSG.AGLEmbedding

namespace CFSG.LieType.SemisimpleCentralizers.Held
open CFSG.Open
open scoped MatrixGroups

public theorem isComponentOf_subgroupOf_top_of {G : Type*} [Group G] {L K : Subgroup G}
    (hL : IsComponentOf L K) : IsComponentOf (L.subgroupOf K) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · exact CFSG.Open.IsSubnormal.of_mathlib
      ((CFSG.Open.IsSubnormal.iff_subgroupOf hL.1).mp hL.2.1)
  · exact CFSG.Open.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hL.1) hL.2.2

end CFSG.LieType.SemisimpleCentralizers.Held

namespace CFSG.CGT.Foote82.BAS
open CFSG.Open
open scoped Matrix

public theorem _root_.CFSG.StandardType.TableCRes.isComponentOf_map_injective {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ)
    (hf : Function.Injective f) {H K : Subgroup Γ} (h : IsComponentOf H K) :
    IsComponentOf (H.map f) (K.map f) :=
  ⟨Subgroup.map_mono h.1, h.2.1.map f,
    Open.IsQuasisimple.of_mulEquiv (H.equivMapOfInjective f hf).symm h.2.2⟩

end CFSG.CGT.Foote82.BAS

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S172B.Cent.comp_cases_orthDerived_aux1 {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) {A B : Subgroup G} (h : IsComponentOf A B) :
    IsComponentOf (A.map f) (B.map f) :=
  ⟨Subgroup.map_mono h.1, I142N.isSubnormal_map f h.2.1,
    GLTheoremB.MovingAround.Lemma1314.openQuasi_of_equiv (Subgroup.equivMapOfInjective A f hf) h.2.2⟩

end CFSG.LocalAnalysis.GLTheoremA.HSubT

namespace CFSG.StandardType.ClassicalPosition
open CFSG.Assembly

public lemma bmstm_isComponentOf_map {X Y : Type} [Group X] [Group Y] (φ : X ≃* Y)
    {L K : Subgroup X} (h : IsComponentOf L K) :
    IsComponentOf (L.map φ.toMonoidHom) (K.map φ.toMonoidHom) :=
  ⟨Subgroup.map_mono h.1, h.2.1.map φ.toMonoidHom,
    CFSG.Assembly.IsQuasisimple.of_mulEquiv (MulEquiv.subgroupMap φ L).symm h.2.2⟩

end CFSG.StandardType.ClassicalPosition
