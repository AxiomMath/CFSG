module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.Defs
public import CFSG.LocalAnalysis.ComponentClassification.Components
public import CFSG.LocalAnalysis.ComponentClassification.Quasisimple

public section

open CFSG.Open

namespace CFSG.ComponentClassification.LocalComponents

theorem of_overgroup {G : Type*} [Group G] {component overgroup : Subgroup G}
    (hcomponent : IsComponentOf component ⊤) (hle : component ≤ overgroup) :
    IsComponentOf (component.subgroupOf overgroup) ⊤ := by
  refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe hle) hcomponent.2.2⟩
  apply IsSubnormal.of_mathlib
  exact (IsSubnormal.mathlib hcomponent.2.1
    Subgroup.IsSubnormal.top).subgroupOf

theorem image {G H : Type*} [Group G] [Group H] {component : Subgroup G}
    (hcomponent : IsComponentOf component ⊤) (quotient : G →* H)
    (hsurjective : Function.Surjective quotient) (hnotKilled : ¬ component ≤ quotient.ker) :
    IsComponentOf (component.map quotient) ⊤ := by
  let image := component.map quotient
  let restriction : component →* image :=
    (quotient.domRestrict component).codRestrict image
      fun element => Subgroup.mem_map_of_mem quotient element.property
  have hrestriction : Function.Surjective restriction := by
    intro element
    obtain ⟨lift, hmem, hlift⟩ := Subgroup.mem_map.mp element.property
    exact ⟨⟨lift, hmem⟩, Subtype.ext hlift⟩
  have hkernel : restriction.ker ≠ ⊤ := by
    intro htop
    apply hnotKilled
    intro element hmem
    have hone : restriction ⟨element, hmem⟩ = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [htop]
      exact Subgroup.mem_top _
    exact congrArg Subtype.val hone
  have hquasisimple := Quasisimple.central_quotient hcomponent.2.2 restriction.ker
    (Quasisimple.normal_le_center_of_ne_top hcomponent.2.2 restriction.ker hkernel)
  refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv
    (QuotientGroup.liftEquiv restriction.ker hrestriction rfl).symm hquasisimple⟩
  apply IsSubnormal.of_mathlib
  exact (IsSubnormal.mathlib hcomponent.2.1
    Subgroup.IsSubnormal.top).map hsurjective

theorem normal_contains_or_commutes {G : Type*} [Group G] [Finite G]
    (component normalSubgroup : Subgroup G) (hcomponent : IsComponentOf component ⊤)
    [normalSubgroup.Normal] :
    component ≤ normalSubgroup ∨ ⁅component, normalSubgroup⁆ = ⊥ := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind cardinal hinduction =>
      have hsubnormal := IsSubnormal.mathlib hcomponent.2.1
        Subgroup.IsSubnormal.top
      rcases hsubnormal.lt_normal with htop | ⟨overgroup, hnormal, hle, hproper⟩
      · have hquasisimple : IsQuasisimple G := by
          have hquasisimple := hcomponent.2.2
          rw [htop] at hquasisimple
          exact Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv.symm hquasisimple
        rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hquasisimple normalSubgroup with
          hcentral | hnormalTop
        · right
          rw [htop]
          exact Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr hcentral
        · left
          rw [hnormalTop]
          exact le_top
      · let : overgroup.Normal := hnormal
        have hsmaller : Nat.card overgroup < cardinal := by
          have hleCard := overgroup.card_le_card_group
          have hneCard : Nat.card overgroup ≠ Nat.card G := fun heq =>
            (ne_of_lt hproper) (overgroup.card_eq_iff_eq_top.mp heq)
          omega
        have hlocal := hinduction (Nat.card overgroup) hsmaller
          (component.subgroupOf overgroup) (normalSubgroup.subgroupOf overgroup)
          (of_overgroup hcomponent hle) rfl
        rcases hlocal with hcontained | hcommute
        · left
          intro element hmem
          exact hcontained (show (⟨element, hle hmem⟩ : overgroup) ∈
            component.subgroupOf overgroup from hmem)
        · right
          have hintersection : ⁅component, normalSubgroup ⊓ overgroup⁆ = ⊥ := by
            have hmap := congrArg (Subgroup.map overgroup.subtype) hcommute
            simpa only [Subgroup.map_commutator,
              Subgroup.map_subgroupOf_eq_of_le hle, Subgroup.subgroupOf_map_subtype,
              Subgroup.map_bot] using hmap
          have hdisplacement : ⁅component, normalSubgroup⁆ ≤ normalSubgroup ⊓ overgroup := by
            apply le_inf
            · exact Subgroup.commutator_le_right component normalSubgroup
            · exact (Subgroup.commutator_mono hle le_rfl).trans
                (Subgroup.commutator_le_left overgroup normalSubgroup)
          have hdouble : ⁅⁅component, normalSubgroup⁆, component⁆ = ⊥ := by
            apply le_antisymm _ bot_le
            have hbound := Subgroup.commutator_mono hdisplacement
              (le_rfl : component ≤ component)
            rw [Subgroup.commutator_comm (normalSubgroup ⊓ overgroup) component,
              hintersection] at hbound
            exact hbound
          let : Group.IsPerfect component := ⟨hcomponent.2.2.1⟩
          exact Quasisimple.perfect_double_commutator component normalSubgroup hdouble

theorem subnormal_contains_or_commutes {G : Type*} [Group G] [Finite G]
    (component subgroup : Subgroup G) (hcomponent : IsComponentOf component ⊤)
    (hsubnormal : IsSubnormal subgroup ⊤) :
    component ≤ subgroup ∨ ⁅component, subgroup⁆ = ⊥ := by
  have hchain := IsSubnormal.mathlib hsubnormal Subgroup.IsSubnormal.top
  clear hsubnormal
  induction hchain with
  | top => exact Or.inl le_top
  | step lower upper hle hsubnormal hnormal hinduction =>
      rcases hinduction with hcontained | hcommutes
      · let : (lower.subgroupOf upper).Normal := hnormal
        have hlocal := normal_contains_or_commutes (component.subgroupOf upper)
          (lower.subgroupOf upper) (of_overgroup hcomponent hcontained)
        rcases hlocal with hlocalContained | hlocalCommutes
        · left
          intro element hmem
          exact hlocalContained (show (⟨element, hcontained hmem⟩ : upper) ∈
            component.subgroupOf upper from hmem)
        · right
          have hmap := congrArg (Subgroup.map upper.subtype) hlocalCommutes
          simpa only [Subgroup.map_commutator,
            Subgroup.map_subgroupOf_eq_of_le hcontained,
            Subgroup.map_subgroupOf_eq_of_le hle, Subgroup.map_bot] using hmap
      · right
        apply le_antisymm _ bot_le
        have hbound := Subgroup.commutator_mono (le_rfl : component ≤ component) hle
        rw [hcommutes] at hbound
        exact hbound

theorem eq_of_le {G : Type*} [Group G] (first second : Subgroup G)
    (hfirst : IsComponentOf first ⊤) (hsecond : IsComponentOf second ⊤)
    (hle : first ≤ second) : first = second := by
  have hlocal := of_overgroup hfirst hle
  let : Group.IsPerfect (first.subgroupOf second) := ⟨hlocal.2.2.1⟩
  rcases Quasisimple.perfect_subnormal_eq_bot_or_eq_top hsecond.2.2
      (first.subgroupOf second) hlocal.2.1 with hbot | htop
  · have hfirstBot : first = ⊥ := by
      have hmap := congrArg (Subgroup.map second.subtype) hbot
      simpa only [Subgroup.map_subgroupOf_eq_of_le hle, Subgroup.map_bot] using hmap
    let : Nontrivial first := Quasisimple.nontrivial hfirst.2.2
    exact ((first.nontrivial_iff_ne_bot.mp inferInstance) hfirstBot).elim
  · exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)

theorem commute_of_ne {G : Type*} [Group G] [Finite G] (first second : Subgroup G)
    (hfirst : IsComponentOf first ⊤) (hsecond : IsComponentOf second ⊤)
    (hne : first ≠ second) : ⁅first, second⁆ = ⊥ := by
  rcases subnormal_contains_or_commutes first second hfirst hsecond.2.1 with hle | hcommutes
  · exact (hne (eq_of_le first second hfirst hsecond hle)).elim
  · exact hcommutes

theorem commutes_with_solvable_subnormal {G : Type*} [Group G] [Finite G]
    (component solvableSubgroup : Subgroup G) (hcomponent : IsComponentOf component ⊤)
    (hsubnormal : IsSubnormal solvableSubgroup ⊤) [Group.IsSolvable solvableSubgroup] :
    ⁅component, solvableSubgroup⁆ = ⊥ := by
  rcases subnormal_contains_or_commutes component solvableSubgroup hcomponent hsubnormal with
    hcontained | hcommutes
  · let : Group.IsPerfect component := ⟨hcomponent.2.2.1⟩
    let : Nontrivial component := Quasisimple.nontrivial hcomponent.2.2
    let : Group.IsSolvable component := Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective hcontained)
    exact (Group.IsPerfect.not_isSolvable component inferInstance).elim
  · exact hcommutes

theorem equiv_iff {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H)
    (component : Subgroup G) :
    IsComponentOf (component.map equivalence.toMonoidHom) ⊤ ↔
      IsComponentOf component ⊤ := by
  constructor
  · intro hcomponent
    have hsubnormal := IsSubnormal.mathlib hcomponent.2.1
      Subgroup.IsSubnormal.top
    have hmap : (component.map equivalence.toMonoidHom).map equivalence.symm.toMonoidHom =
        component := by
      ext element
      constructor
      · rintro ⟨image, ⟨lift, hmem, rfl⟩, rfl⟩
        change equivalence.symm (equivalence lift) ∈ component
        rw [equivalence.symm_apply_apply]
        exact hmem
      · intro hmem
        exact ⟨equivalence element, ⟨element, hmem, rfl⟩,
          equivalence.symm_apply_apply element⟩
    refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv
      (component.equivMapOfInjective equivalence.toMonoidHom equivalence.injective)
      hcomponent.2.2⟩
    apply IsSubnormal.of_mathlib
    have hchain := hsubnormal.map (f := equivalence.symm.toMonoidHom)
      equivalence.symm.surjective
    rw [hmap] at hchain
    exact hchain
  · intro hcomponent
    refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv
      (component.equivMapOfInjective equivalence.toMonoidHom equivalence.injective).symm
      hcomponent.2.2⟩
    apply IsSubnormal.of_mathlib
    exact (IsSubnormal.mathlib hcomponent.2.1
      Subgroup.IsSubnormal.top).map equivalence.surjective

theorem of_subnormal_subgroup {G : Type*} [Group G] (subgroup : Subgroup G)
    (hsubnormal : IsSubnormal subgroup ⊤) (component : Subgroup subgroup)
    (hcomponent : IsComponentOf component ⊤) :
    IsComponentOf (component.map subgroup.subtype) ⊤ := by
  refine ⟨le_top, ?_, Open.IsQuasisimple.of_mulEquiv
    (component.equivMapOfInjective subgroup.subtype subgroup.subtype_injective).symm
    hcomponent.2.2⟩
  apply IsSubnormal.of_mathlib
  exact (IsSubnormal.mathlib hcomponent.2.1 Subgroup.IsSubnormal.top).trans'
    (IsSubnormal.mathlib hsubnormal Subgroup.IsSubnormal.top)

end CFSG.ComponentClassification.LocalComponents

end

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open

public theorem commutator_eq_bot_of_normalizes {Q : Type*} [Group Q] [Finite Q] {K S : Subgroup Q}
    (hK : IsComponentOf K ⊤) (hS : IsPGroup 2 S) (hKS : K ≤ Subgroup.normalizer (S : Set Q)) :
    ⁅K, S⁆ = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSH : S ≤ S ⊔ K := le_sup_left
  have hKH : K ≤ S ⊔ K := le_sup_right
  have hnorm : (S.subgroupOf (S ⊔ K)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hSH).2 (sup_le Subgroup.le_normalizer hKS)
  have hp2 : IsPGroup 2 ↥(S.subgroupOf (S ⊔ K)) :=
    hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSH).symm
  have : Group.IsNilpotent ↥(S.subgroupOf (S ⊔ K)) := hp2.isNilpotent
  have hsub : IsSubnormal (S.subgroupOf (S ⊔ K)) ⊤ :=
    IsSubnormal.of_mathlib hnorm.isSubnormal
  have h := CFSG.ComponentClassification.LocalComponents.commutes_with_solvable_subnormal
    (K.subgroupOf (S ⊔ K)) (S.subgroupOf (S ⊔ K))
    (CFSG.ComponentClassification.LocalComponents.of_overgroup hK hKH) hsub
  have hmap := congrArg (Subgroup.map (S ⊔ K).subtype) h
  simpa only [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hKH,
    Subgroup.map_subgroupOf_eq_of_le hSH, Subgroup.map_bot] using hmap

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm
open CFSG.Open
open Subgroup
variable {Z : Type} [Group Z] [Finite Z]

public theorem component_commute {L₁ L₂ : Subgroup Z} (h₁ : IsComponentOf L₁ ⊤)
    (h₂ : IsComponentOf L₂ ⊤) (h12 : L₁ ≠ L₂) {a b : Z} (ha : a ∈ L₁) (hb : b ∈ L₂) :
    a * b = b * a := by
  have hcomm := CFSG.ComponentClassification.LocalComponents.commute_of_ne L₁ L₂ h₁ h₂ h12
  have hmem := Subgroup.commutator_mem_commutator ha hb
  rw [hcomm, Subgroup.mem_bot] at hmem
  exact commutatorElement_eq_one_iff_mul_comm.mp hmem

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm

namespace CFSG.Goldschmidt.Red2
open CFSG.Open
open CFSG.ComponentClassification
variable {G : Type*} [Group G]

public theorem _root_.CFSG.AGLEmbedding.le_centralizer_of_component_ne [Finite G] {K L : Subgroup G} (hK : IsComponentOf K ⊤)
    (hL : IsComponentOf L ⊤) (hne : K ≠ L) : K ≤ Subgroup.centralizer (L : Set G) :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mp (LocalComponents.commute_of_ne K L hK hL hne)

end CFSG.Goldschmidt.Red2

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Cl.CompSetting
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {Y : Type} [Group Y] [Finite Y]

public theorem comp_le_centralizer {K L : Subgroup Y} (hK : IsComponentOf K ⊤) (hL : IsComponentOf L ⊤)
    (hne : K ≠ L) : K ≤ centralizer (L : Set Y) :=
  commutator_eq_bot_iff_le_centralizer.mp
    (CFSG.ComponentClassification.LocalComponents.commute_of_ne K L hK hL hne)

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Cl.CompSetting

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem nf5_normal_of_unique {L : Subgroup Y} (hL : IsComponentOf L ⊤)
    (hall : ∀ L' : Subgroup Y, IsComponentOf L' ⊤ → L' = L) : L.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hc : IsComponentOf (L.map (MulAut.conj g).toMonoidHom) ⊤ :=
    (CFSG.ComponentClassification.LocalComponents.equiv_iff (MulAut.conj g) L).mpr hL
  have hmem : g * n * g⁻¹ ∈ L.map (MulAut.conj g).toMonoidHom := ⟨n, hn, rfl⟩
  rw [hall _ hc] at hmem
  exact hmem

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.mul_comm_of_components_ne_crit {G : Type*} [Group G] [Finite G] {C K L : Subgroup G}
    (hK : IsComponentOf K C) (hL : IsComponentOf L C) (hne : K ≠ L) {a b : G} (ha : a ∈ K)
    (hb : b ∈ L) : a * b = b * a := by
  have hcomp : ∀ {X : Subgroup G}, IsComponentOf X C → IsComponentOf (X.subgroupOf C) ⊤ := by
    intro X hX
    refine ⟨le_top, ?_, CFSG.Open.IsQuasisimple.of_mulEquiv
      (Subgroup.subgroupOfEquivOfLe hX.1) hX.2.2⟩
    have h1 := hX.2.1.comap C.subtype
    rwa [show C.comap C.subtype = ⊤ from Subgroup.subgroupOf_self C] at h1
  have hne' : K.subgroupOf C ≠ L.subgroupOf C := by
    intro h
    apply hne
    have h' := Subgroup.subgroupOf_inj.mp h
    rwa [inf_eq_left.mpr hK.1, inf_eq_left.mpr hL.1] at h'
  have h := CFSG.ComponentClassification.LocalComponents.commute_of_ne _ _ (hcomp hK) (hcomp hL)
    hne'
  have hmem := Subgroup.commutator_mem_commutator
    (show (⟨a, hK.1 ha⟩ : ↥C) ∈ K.subgroupOf C from ha)
    (show (⟨b, hL.1 hb⟩ : ↥C) ∈ L.subgroupOf C from hb)
  rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
  exact congrArg Subtype.val hmem

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
variable {K : Type} [Group K] [Finite K]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139.le_centralizer_of_ne_comp {J J' : Subgroup K} (hJ : IsComponentOf J ⊤)
    (hJ' : IsComponentOf J' ⊤) (hne : J ≠ J') : J' ≤ centralizer (J : Set K) :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (CFSG.ComponentClassification.LocalComponents.commute_of_ne J' J hJ' hJ hne.symm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs245
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

public theorem le_centralizer_of_ne_component {K L : Subgroup X} (hK : IsComponentOf K ⊤)
    (hL : IsComponentOf L ⊤) (hne : L ≠ K) : L ≤ Subgroup.centralizer (K : Set X) :=
  fun _ ha => Subgroup.mem_centralizer_iff.2 fun _ hb => RankFourTheoremC.PEmpty.P64Asm.component_commute hK hL hne.symm hb ha

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs245

namespace CFSG.StandardType.QTwo
open CFSG.Assembly

public theorem plh_eq_of_isComponentOf_of_le {G : Type*} [Group G] [Finite G]
    {A B K : Subgroup G} (hA : IsComponentOf A K) (hB : IsComponentOf B K) (hAB : A ≤ B) :
    A = B := by
  have hA' := plh_isComponentOf_subgroupOf_top hA
  have hB' := plh_isComponentOf_subgroupOf_top hB
  have hle : A.subgroupOf K ≤ B.subgroupOf K := by
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hAB hx
  have h := CFSG.ComponentClassification.LocalComponents.eq_of_le
    (A.subgroupOf K) (B.subgroupOf K) hA' hB' hle
  have h' := Subgroup.subgroupOf_inj.mp h
  rwa [inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at h'

end CFSG.StandardType.QTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
variable {K : Type} [Group K] [Finite K]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise

public theorem s15_semiBot_commute_of_isComponentOf_ne {X : Type*} [Group X] [Finite X]
    {A B K : Subgroup X} (hA : IsComponentOf A K) (hB : IsComponentOf B K) (hne : A ≠ B) :
    ⁅A, B⁆ = ⊥ := by
  have hA' : IsComponentOf (A.subgroupOf K) ⊤ := LieType.SemisimpleCentralizers.Held.isComponentOf_subgroupOf_top_of hA
  have hB' : IsComponentOf (B.subgroupOf K) ⊤ := LieType.SemisimpleCentralizers.Held.isComponentOf_subgroupOf_top_of hB
  have hne' : A.subgroupOf K ≠ B.subgroupOf K := by
    intro h
    exact hne (by
      have := Subgroup.subgroupOf_inj.mp h
      rwa [inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at this)
  have h := CFSG.ComponentClassification.LocalComponents.commute_of_ne
    (A.subgroupOf K) (B.subgroupOf K) hA' hB' hne'
  have hmap := congrArg (Subgroup.map K.subtype) h
  rwa [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA.1,
    Subgroup.map_subgroupOf_eq_of_le hB.1, Subgroup.map_bot] at hmap

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
