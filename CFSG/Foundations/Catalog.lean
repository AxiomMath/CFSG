module

public import CFSG.Assembly.InCatalog
public import CFSG.Foundations.Basic

public section

namespace CFSG

@[expose] def IsKGroup (X : Type) [Group X] : Prop :=
  KCore.KGroupAllSimple Assembly.InCatalog X

@[expose] def IsKProper (X : Type) [Group X] : Prop :=
  ∀ H : Subgroup X, H ≠ ⊤ → IsKGroup H

@[expose] def IsSQTK (H : Type) [Group H] : Prop :=
  IsStronglyQuasithin H ∧ IsKGroup H

theorem isKGroup_iff_kGroupAllSimple {X : Type} [Group X] :
    IsKGroup X ↔ KCore.KGroupAllSimple Assembly.InCatalog X :=
  Iff.rfl

theorem isKProper_iff_kProperAllSimple {X : Type} [Group X] :
    IsKProper X ↔ KCore.KProperAllSimple Assembly.InCatalog X :=
  Iff.rfl

theorem isSQTK_iff_sQTKOver {H : Type} [Group H] :
    IsSQTK H ↔ KCore.SQTKOver Assembly.InCatalog IsStronglyQuasithin H :=
  Iff.rfl

theorem IsKGroup.subgroup {X : Type} [Group X] (hX : IsKGroup X) (H : Subgroup X) :
    IsKGroup H :=
  KCore.KGroupAllSimple.subgroup Assembly.inCatalog_isoInvariant hX H

theorem IsKGroup.quotient {X : Type} [Group X] (hX : IsKGroup X) (M : Subgroup X) [M.Normal] :
    IsKGroup (X ⧸ M) :=
  KCore.KGroupAllSimple.quotient Assembly.inCatalog_isoInvariant hX M

theorem IsKGroup.of_surjective {X Y : Type} [Group X] [Group Y] (hX : IsKGroup X) (f : X →* Y)
    (hf : Function.Surjective f) : IsKGroup Y :=
  KCore.KGroupAllSimple.of_surjective Assembly.inCatalog_isoInvariant hX f hf

theorem IsKGroup.of_injective {X Y : Type} [Group X] [Group Y] (hY : IsKGroup Y) (f : X →* Y)
    (hf : Function.Injective f) : IsKGroup X :=
  KCore.KGroupAllSimple.of_injective Assembly.inCatalog_isoInvariant hY f hf

theorem IsKGroup.of_mulEquiv {X Y : Type} [Group X] [Group Y] (hY : IsKGroup Y) (e : X ≃* Y) :
    IsKGroup X :=
  KCore.KGroupAllSimple.of_mulEquiv Assembly.inCatalog_isoInvariant hY e

theorem IsKGroup.inCatalog_of_surjective {X : Type} [Group X] (hX : IsKGroup X) (K : Subgroup X)
    {S : Type} [Group S] [IsSimpleGroup S] (φ : K →* S) (hφ : Function.Surjective φ) :
    Assembly.InCatalog S :=
  KCore.KGroupAllSimple.catalogue_of_surjective Assembly.inCatalog_isoInvariant hX K φ hφ

@[expose] def IsQTKE (G : Type) [Group G] : Prop :=
  IsKProper G ∧ IsEvenCharacteristic G ∧ twoLocalOddRank G ≤ 2

end CFSG

end

namespace CFSG.RankThree.PartOne.N143

public theorem isKGroup_of_section {L M : Type} [Group L] [Group M] (hL : CFSG.IsKGroup L)
    (H : Subgroup L) (π : H →* M) (hπ : Function.Surjective π) : CFSG.IsKGroup M :=
  (hL.subgroup H).of_surjective π hπ

end CFSG.RankThree.PartOne.N143

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem cbvIsKGroup {G K : Subgroup (MulAut V)} (hG : CFSG.IsKGroup ↥G) (hKG : K ≤ G) :
    CFSG.IsKGroup ↥K :=
  IsKGroup.of_surjective (IsKGroup.subgroup hG (K.subgroupOf G))
    (Subgroup.subgroupOfEquivOfLe hKG).toMonoidHom (Subgroup.subgroupOfEquivOfLe hKG).surjective

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.StandardType
open CFSG.Assembly
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem ggIsElementaryAbelian {p : ℕ} {D : Subgroup G} (hD : IsElemAbelian p D) :
    CFSG.IsElementaryAbelian p ↥D :=
  { toIsMulCommutative := hD.1
    exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun d =>
      Subtype.ext (by simpa using hD.2 d d.2) }

end CFSG.StandardType

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S2
open Subgroup
open CFSG
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem exists_isComponent_of_layer_ne_bot (h : layer X ≠ ⊥) : ∃ J : Subgroup X, IsComponent J := by
  by_contra hno
  push Not at hno
  apply h
  have : {K : Subgroup X | IsComponent K} = ∅ := Set.eq_empty_iff_forall_notMem.2 hno
  simp only [CFSG.layer.eq_sSup]
  rw [this, sSup_empty]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S2

namespace CFSG.LocalAnalysis.ComponentInitial

public theorem isKProper_of_kProper {G : Type} [Group G] [Finite G]
    (h : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G) : CFSG.IsKProper G :=
  CFSG.KCore.KProperNonab.kProperAllSimple CFSG.Assembly.inCatalog_isoInvariant
    CFSG.Assembly.inCatalog_containsAbelianSimple h

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.RankThree.PartTwo.Sec4

public theorem vacPRank_le_two_of_card_le {X : Type*} [Group X]
    (h : ∀ B : Subgroup X, CFSG.Assembly.IsElemAbelian 3 B → Nat.card B ≤ 9) :
    CFSG.pRank 3 X ≤ 2 := by
  refine csSup_le' ?_
  rintro r ⟨B, hB, hcard⟩
  have hB' : CFSG.Assembly.IsElemAbelian 3 B :=
    ⟨hB.toIsMulCommutative, fun x hx => elemPow_eq_one_of_isElementaryAbelian (A := B) x hx⟩
  have h9 := h B hB'
  rw [hcard, show (9 : ℕ) = 3 ^ 2 by norm_num] at h9
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h9

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.LocalAnalysis.UniquenessCase.UC6S846
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_pCoreOf (L : Subgroup G) : IsPGroup 2 (pCoreOf 2 L) := by
  unfold pCoreOf
  exact (CFSG.pCore_isPGroup (p := 2) (G := ↥L)).map L.subtype

end CFSG.LocalAnalysis.UniquenessCase.UC6S846

namespace CFSG.QuasithinUnique.I32
variable {G : Type*} [Group G]

public theorem conjugate_iSup {ι : Sort*} (H : ι → Subgroup G) (g : G) :
    CFSG.conjugate (⨆ i, H i) g = ⨆ i, CFSG.conjugate (H i) g := by
  unfold CFSG.conjugate
  exact Subgroup.map_iSup _ _

end CFSG.QuasithinUnique.I32

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue

public theorem le_pRank_of_card {X : Type*} [Group X] [Finite X] {A : Subgroup X}
    (hA : IsElementaryAbelian 2 ↥A) {r : ℕ} (hr : Nat.card A = 2 ^ r) : r ≤ pRank 2 X := by
  refine le_csSup ⟨Nat.card X, ?_⟩ ⟨A, hA, hr⟩
  rintro s ⟨B, -, hB⟩
  calc s ≤ 2 ^ s := (Nat.lt_pow_self (by norm_num)).le
    _ = Nat.card B := hB.symm
    _ ≤ Nat.card X := Subgroup.card_le_card_group B

end CFSG.GH74.GLS.Stage1.Thm6.Glue
