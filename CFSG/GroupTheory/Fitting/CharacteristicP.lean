module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CharacteristicPrimeInheritance
import CFSG.GroupTheory.PCore.Transport

public section

namespace CFSG

variable {G : Type*} [Group G]

theorem isComponent_iff_open (L : Subgroup G) :
    IsComponent L ↔ Open.IsComponentOf L ⊤ := by
  constructor
  · rintro ⟨⟨hperfect, hsimple, _⟩, hsubnormal⟩
    exact ⟨le_top, Open.IsSubnormal.of_mathlib hsubnormal,
      hperfect.commutator_eq_top, hsimple⟩
  · rintro ⟨_, hsubnormal, hperfect, hsimple⟩
    have hquasisimple : Open.IsQuasisimple L := ⟨hperfect, hsimple⟩
    exact ⟨⟨⟨hperfect⟩, hsimple,
        ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian L hquasisimple⟩,
      Open.IsSubnormal.mathlib hsubnormal
        Subgroup.IsSubnormal.top⟩

theorem layer_eq_componentClassification (G : Type*) [Group G] :
    layer G = ComponentClassification.Layer.subgroup G :=
  WholeGroup.layerOf_congr isComponent_iff_open

theorem generalizedFitting_eq_componentClassification (G : Type*) [Group G] :
    generalizedFitting G = ComponentClassification.GeneralizedFitting.subgroup G := by
  rw [generalizedFitting, ComponentClassification.GeneralizedFitting.subgroup,
    layer_eq_componentClassification]
  rfl

theorem centralizer_generalizedFitting_le (G : Type*) [Group G] [Finite G] :
    Subgroup.centralizer (generalizedFitting G : Set G) ≤ generalizedFitting G := by
  rw [generalizedFitting_eq_componentClassification]
  exact ComponentClassification.GeneralizedFitting.centralizer_le G

theorem isCharacteristicP_of_pPrimeCore_eq_bot_of_layer_eq_bot
    (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hcore : pPrimeCore p G = ⊥) (hlayer : layer G = ⊥) : IsCharacteristicP p G := by
  have hgeneralized : generalizedFitting G = pCore p G := by
    rw [generalizedFitting, hlayer, sup_bot_eq, Fitting_eq_pcore G p hcore]
  change Subgroup.centralizer (pCore p G : Set G) ≤ pCore p G
  rw [← hgeneralized]
  exact centralizer_generalizedFitting_le G

theorem pCore_eq_open (G : Type*) [Group G] (p : ℕ) :
    pCore p G = Open.pCore p G := (Open.pCore_eq_pCore p G).symm

theorem pPrimeCore_eq_bot_of_isCharacteristicP
    (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hchar : IsCharacteristicP p G) : pPrimeCore p G = ⊥ := by
  have hopen : Subgroup.centralizer (Open.pCore p G : Set G) ≤ Open.pCore p G := by
    exact (show Subgroup.centralizer (pCore p G : Set G) ≤ pCore p G from hchar)
  exact RankThreeCoreUniqueness.Helpers.self_centralizing_pCore_primeComplementCore_eq_bot
    p Fact.out hopen

theorem layer_eq_bot_of_isCharacteristicP
    (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hchar : IsCharacteristicP p G) : layer G = ⊥ := by
  let : (pCore p G).Normal := pCore_normal (p := p)
  let : Group.IsNilpotent (pCore p G) := (pCore_isPGroup (p := p)).isNilpotent
  let : Group.IsSolvable (pCore p G) := inferInstance
  have hsubnormal : Open.IsSubnormal (pCore p G) ⊤ :=
    Open.IsSubnormal.of_mathlib
      (inferInstance : (pCore p G).Normal).isSubnormal
  have hcommutes := ComponentClassification.Layer.commutes_with_solvable_subnormal
    (pCore p G) hsubnormal
  have hbound : ComponentClassification.Layer.subgroup G ≤ pCore p G :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes).trans hchar
  let : Group.IsSolvable (ComponentClassification.Layer.subgroup G) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hbound)
  let : Group.IsPerfect (ComponentClassification.Layer.subgroup G) :=
    ComponentClassification.Layer.perfect G
  let : Subsingleton (ComponentClassification.Layer.subgroup G) :=
    ComponentClassification.SolvableKernelContainment.perfect_solvable_subsingleton
  rw [layer_eq_componentClassification]
  exact Subgroup.eq_bot_of_subsingleton _

theorem isCharacteristicP_iff_generalizedFitting_eq_pCore
    (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    IsCharacteristicP p G ↔ generalizedFitting G = pCore p G := by
  constructor
  · intro hchar
    rw [generalizedFitting, layer_eq_bot_of_isCharacteristicP G p hchar, sup_bot_eq,
      Fitting_eq_pcore G p (pPrimeCore_eq_bot_of_isCharacteristicP G p hchar)]
  · intro heq
    change Subgroup.centralizer (pCore p G : Set G) ≤ pCore p G
    rw [← heq]
    exact centralizer_generalizedFitting_le G

end CFSG

end

namespace CFSG.ClassicalInvolution.ModelFacts

public theorem native_isQuasisimple {G : Type*} [Group G] (h : CFSG.Open.IsQuasisimple G) :
    CFSG.IsQuasisimple G :=
  ⟨⟨h.1⟩, h.2, ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian G h⟩

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.ComponentClassification.RankTwoChar2C0
open Subgroup
open CFSG

public theorem _root_.CFSG.CGT.PushingUpLit.T2K.isCharacteristicP_of_normal' {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (N : Subgroup K) [N.Normal] (hK : IsCharacteristicP p K) : IsCharacteristicP p ↥N := by
  have hKF := (isCharacteristicP_iff_generalizedFitting_eq_pCore K p).mp hK
  have hmono := CFSG.ComponentClassification.GeneralizedFitting.normal_monotone N
  rw [← generalizedFitting_eq_componentClassification,
    ← generalizedFitting_eq_componentClassification, hKF] at hmono
  have hFp : IsPGroup p ↥(generalizedFitting ↥N) := by
    have h := (pCore_isPGroup (p := p) (G := K)).to_le hmono
    exact h.of_injective ((generalizedFitting ↥N).equivMapOfInjective N.subtype
      N.subtype_injective).toMonoidHom (MulEquiv.injective _)
  have hFn : (generalizedFitting ↥N).Normal := by
    rw [generalizedFitting_eq_componentClassification]
    exact CFSG.ComponentClassification.GeneralizedFitting.normal _
  have hFO : generalizedFitting ↥N ≤ pCore p ↥N := le_sSup ⟨hFn, hFp⟩
  change centralizer (pCore p ↥N : Set ↥N) ≤ pCore p ↥N
  exact (centralizer_le hFO).trans ((centralizer_generalizedFitting_le ↥N).trans hFO)

end CFSG.ComponentClassification.RankTwoChar2C0

namespace CFSG.GH74.Uniqueness.SU.SU7.Gen

public theorem normal_generalizedFitting (X : Type*) [Group X] : (CFSG.generalizedFitting X).Normal := by
  rw [CFSG.generalizedFitting_eq_componentClassification]
  exact CFSG.ComponentClassification.GeneralizedFitting.normal X

end CFSG.GH74.Uniqueness.SU.SU7.Gen

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem le_layer_of_isComponentOf {L : Subgroup X} (hL : IsComponentOf L ⊤) :
    L ≤ CFSG.layer X :=
  le_sSup ((CFSG.isComponent_iff_open L).mpr hL)

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.GLTheoremA.P55

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.eq_bot_of_le_fitting_415 {Q : Type} [Group Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcore : CFSG.pPrimeCore p Q = ⊥)
    {T : Subgroup Q} (hT : IsPGroup 2 T)
    (hc : T ≤ Subgroup.centralizer (CFSG.generalizedFitting Q : Set Q)) : T = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : T ≤ CFSG.fittingSubgroup Q := by
    have h := CFSG.ComponentClassification.GeneralizedFitting.centralizer_le_fitting Q
    rw [← CFSG.generalizedFitting_eq_componentClassification] at h
    exact hc.trans h
  have hpT : IsPGroup p T :=
    (CFSG.pCore_isPGroup (p := p) (G := Q)).to_le (h1.trans (CFSG.Fitting_eq_pcore Q p hcore).le)
  exact disjoint_self.1 (IsPGroup.disjoint_of_ne 2 p hp2.symm T T hT hpT)

end CFSG.LocalAnalysis.GLTheoremA.P55

namespace CFSG.ComponentClassification.RankTwoHypIIUnitary
open Subgroup

public theorem _root_.CFSG.Sporadic.HNOddCore.oddCore_inf_normal_bot {W : Type*} [Group W] [Finite W] {X C : Subgroup W} (hX : X.Normal)
    (hO : CFSG.oddCore ↥C = ⊥) : CFSG.oddCore ↥(X ⊓ C) = ⊥ := by
  set G := X ⊓ C with hG
  have hchar : (CFSG.oddCore ↥G).Characteristic := OddCore.characteristic G
  set Q := (CFSG.oddCore ↥G).map G.subtype with hQ
  have hQC : Q ≤ C := (map_subtype_le _).trans inf_le_right
  have hodd : Odd (Nat.card Q) := by
    rw [hQ, card_map_of_injective G.subtype_injective]
    exact OddCore.odd_card G
  have hnorm : ∀ c ∈ C, c ∈ normalizer (Q : Set W) := by
    intro c hc
    have hcG : c ∈ normalizer (G : Set W) := by
      rw [mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        exact mem_inf.mpr ⟨hX.conj_mem _ (mem_inf.mp hx).1 c,
          C.mul_mem (C.mul_mem hc (mem_inf.mp hx).2) (C.inv_mem hc)⟩
      · intro hx
        have h1 := hX.conj_mem _ (mem_inf.mp hx).1 c⁻¹
        have h2 := C.mul_mem (C.mul_mem (C.inv_mem hc) (mem_inf.mp hx).2) hc
        refine mem_inf.mpr ⟨?_, ?_⟩
        · simpa [mul_assoc] using h1
        · simpa [mul_assoc] using h2
    have hGc := mem_normalizer_iff_map_conj_eq.mp hcG
    let φ : G ≃* G := ((MulAut.conj c).subgroupMap G).trans (MulEquiv.subgroupCongr hGc)
    have hφ : (CFSG.oddCore ↥G).map φ.toMonoidHom = CFSG.oddCore ↥G :=
      characteristic_iff_map_eq.mp hchar φ
    rw [mem_normalizer_iff_map_conj_eq, hQ, Subgroup.map_map]
    have hcomp : (MulAut.conj c : W →* W).comp G.subtype = G.subtype.comp φ.toMonoidHom := by
      ext g
      rfl
    rw [hcomp, ← Subgroup.map_map, hφ]
  have hn : (Q.subgroupOf C).Normal :=
    (normal_subgroupOf_iff_le_normalizer hQC).mpr fun c hc => hnorm c hc
  have hodd' : Odd (Nat.card (Q.subgroupOf C)) := by
    rwa [Nat.card_congr (subgroupOfEquivOfLe hQC).toEquiv]
  have hle : Q.subgroupOf C ≤ CFSG.oddCore ↥C := le_sSup ⟨hn, hodd'⟩
  rw [hO, le_bot_iff] at hle
  have hQ1 : Q = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hQC hx⟩ : C) ∈ Q.subgroupOf C := hx
    rw [hle] at this
    exact congrArg Subtype.val ((mem_bot).mp this)
  exact (map_eq_bot_iff_of_injective _ G.subtype_injective).mp hQ1

end CFSG.ComponentClassification.RankTwoHypIIUnitary

namespace CFSG.StandardType.SporadicShape
open CFSG
open CFSG.Assembly

public theorem ggSporKRestOverP_isComponent {X : Type} [Group X] {C : Subgroup X}
    (hC : IsComponentOf C ⊤) : CFSG.IsComponent C :=
  (CFSG.isComponent_iff_open C).2 (CFSG.Assembly.isComponentOf_iff_open.1 hC)

end CFSG.StandardType.SporadicShape

namespace CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore.BaseConfig
variable {X : Type} [Group X] [Finite X]

end CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore.BaseConfig

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem nf5_layer_comp_eq {L : Subgroup Y} (hL : IsComponentOf L ⊤)
    (hall : ∀ L' : Subgroup Y, IsComponentOf L' ⊤ → L' = L) : CFSG.layer Y = L := by
  rw [CFSG.layer.eq_sSup]
  apply le_antisymm
  · apply sSup_le
    intro K hK
    exact (hall K ((CFSG.isComponent_iff_open K).mp hK)).le
  · exact le_sSup ((CFSG.isComponent_iff_open L).mpr hL)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

namespace CFSG.ComponentClassification.CatalogueU
open Subgroup

end CFSG.ComponentClassification.CatalogueU

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem inf_centralizer_inSubgroup_gF_le (H : Subgroup G) :
    H ⊓ Subgroup.centralizer ((inSubgroup generalizedFitting H : Subgroup G) : Set G) ≤
      inSubgroup generalizedFitting H := by
  intro x hx
  obtain ⟨hxH, hxC⟩ := Subgroup.mem_inf.mp hx
  have hmem : (⟨x, hxH⟩ : ↥H) ∈
      Subgroup.centralizer ((CFSG.generalizedFitting ↥H : Subgroup ↥H) : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hyG : ((y : ↥H) : G) ∈ inSubgroup generalizedFitting H :=
      Subgroup.mem_map_of_mem H.subtype hy
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC _ hyG)
  exact Subgroup.mem_map_of_mem H.subtype (CFSG.centralizer_generalizedFitting_le ↥H hmem)

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.PartTwo.Sec19.SolSeven

public theorem inf_centralizer_le_of_fitting {G : Type} [Group G] [Finite G] {Y : Subgroup G}
    (hF : generalizedFitting ↥Y = CFSG.pCore 2 ↥Y) :
    Y ⊓ Subgroup.centralizer (CFSG.Open.pCoreOf 2 Y : Set G) ≤ CFSG.Open.pCoreOf 2 Y := by
  rintro y ⟨hyY, hyC⟩
  have h1 : (⟨y, hyY⟩ : Y) ∈ Subgroup.centralizer (generalizedFitting ↥Y : Set ↥Y) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [hF] at hz
    have hz' : (z : G) ∈ CFSG.Open.pCoreOf 2 Y := ⟨z, hz, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hyC _ hz')
  have h2 := centralizer_generalizedFitting_le ↥Y h1
  rw [hF] at h2
  exact ⟨⟨y, hyY⟩, h2, rfl⟩

end CFSG.RankThree.PartTwo.Sec19.SolSeven

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.K148.ExcAux
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.Prop95I1921.isQuasisimple_of_comp {L : Subgroup G} (hL : IsComponentOf L ⊤) :
    CFSG.IsQuasisimple ↥L :=
  ((CFSG.isComponent_iff_open L).2 hL).1

end CFSG.LocalAnalysis.UniquenessCase.UC22.K148.ExcAux

namespace CFSG.Quasithin.G8

public theorem centralizer_generalizedFitting_le_fitting (H : Type*) [Group H] [Finite H] :
    Subgroup.centralizer (CFSG.generalizedFitting H : Set H) ≤ CFSG.fittingSubgroup H := by
  have := CFSG.ComponentClassification.GeneralizedFitting.centralizer_le_fitting H
  rw [← CFSG.generalizedFitting_eq_componentClassification] at this
  exact this

end CFSG.Quasithin.G8

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {X : Type*} [Group X]

public theorem isSubnormal_eq_or_le_center {A B : Subgroup X} (h : IsSubnormal A B)
    (hB : CFSG.Open.IsQuasisimple B) : A = B ∨ A ≤ (Subgroup.center B).map B.subtype := by
  induction h with
  | refl A => exact Or.inl rfl
  | step hAM hn _ ih =>
    rename_i A M
    rcases ih hB with hMB | hM
    · subst hMB
      rcases CFSG.LocalCores.quasisimple_normal_subgroups (ClassicalInvolution.ModelFacts.native_isQuasisimple hB) hn with
        h | h
      · exact Or.inl (le_antisymm hAM (Subgroup.subgroupOf_eq_top.mp h))
      · refine Or.inr fun x hx => ⟨⟨x, hAM hx⟩, h ?_, rfl⟩
        exact hx
    · exact Or.inr (hAM.trans hM)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.Quasithin.Vol2.Ch11.SecA.C10KH

public theorem not_isQuasisimple_of_gF {X : Type*} [Group X] [Finite X]
    (hgF : CFSG.generalizedFitting X = CFSG.fittingSubgroup X)
    (hne : CFSG.fittingSubgroup X ≠ ⊤) : ¬ CFSG.IsQuasisimple X := by
  intro hq
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hq CFSG.fittingSubgroup_normal with h | h
  · exact hne h
  · apply hne
    have hc : Subgroup.centralizer (CFSG.generalizedFitting X : Set X) = ⊤ := by
      rw [hgF, eq_top_iff]
      intro g _
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      exact (Subgroup.mem_center_iff.mp (h hx) g).symm
    have := CFSG.centralizer_generalizedFitting_le X
    rw [hc, hgF] at this
    exact eq_top_iff.mpr this

end CFSG.Quasithin.Vol2.Ch11.SecA.C10KH

namespace CFSG.ClassicalInvolution.ModelFacts
open CFSG.Open

public theorem eq_or_le_center_of_isSubnormal {X : Type*} [Group X] {A B : Subgroup X}
    (h : IsSubnormal A B) (hB : CFSG.IsQuasisimple B) :
    A = B ∨ A ≤ (Subgroup.center B).map B.subtype := by
  induction h with
  | refl A => exact Or.inl rfl
  | step hAM hn _ ih =>
    rename_i A M
    rcases ih hB with hMB | hM
    · subst hMB
      rcases CFSG.LocalCores.quasisimple_normal_subgroups hB hn with h | h
      · exact Or.inl (le_antisymm hAM (Subgroup.subgroupOf_eq_top.mp h))
      · refine Or.inr fun x hx => ⟨⟨x, hAM hx⟩, h ?_, rfl⟩
        exact hx
    · exact Or.inr (hAM.trans hM)

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.EvenSporadicStandard.Induction

public theorem oddCore_eq_bot_of_equiv {G K : Type*} [Group G] [Group K] (e : G ≃* K)
    (h : CFSG.oddCore K = ⊥) : CFSG.oddCore G = ⊥ := by
  refine sSup_eq_bot.2 fun M hM => ?_
  have hn : (M.map e.toMonoidHom).Normal := hM.1.map _ e.surjective
  have hodd : Odd (Nat.card (M.map e.toMonoidHom)) := by
    rw [Subgroup.card_map_of_injective e.injective]
    exact hM.2
  have hle : M.map e.toMonoidHom ≤ CFSG.oddCore K := le_sSup ⟨hn, hodd⟩
  rw [h, le_bot_iff] at hle
  rw [← Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom) M e.injective]
  exact hle

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.ShultStronglyClosedTI
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem odd_card_oddCore_map [Finite G] (N : Subgroup G) :
    Odd (Nat.card ((CFSG.oddCore N).map N.subtype)) := by
  rw [Subgroup.card_map_of_injective N.subtype_injective]
  exact CFSG.ComponentClassification.OddCore.odd_card N

end CFSG.ShultStronglyClosedTI
