module

public import CFSG.LocalAnalysis.ComponentClassification.GSThmBShell
public import CFSG.LocalAnalysis.ComponentClassification.GSLitFixedLayer
public import CFSG.LocalAnalysis.ComponentClassification.GSThmBInputs
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.ComponentClassification.GSThmB

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer
  CFSG.ComponentClassification.UnbalancedCorr

@[expose] def oddTwoCore (Y : Type*) [Group Y] : Subgroup Y :=
  (pCore 2 (Y ⧸ pPrimeCore 2 Y)).comap (QuotientGroup.mk' (pPrimeCore 2 Y))

instance oddTwoCore_normal (Y : Type*) [Group Y] : (oddTwoCore Y).Normal := by
  unfold oddTwoCore pCore
  have : (sSup {K : Subgroup (Y ⧸ pPrimeCore 2 Y) | K.Normal ∧ IsPGroup 2 K}).Normal :=
    Subgroup.sSup_normal _ fun _ hK => hK.1
  exact Subgroup.normal_comap _

variable {H : Type*} [Group H]

@[expose] def oddCoreIn (X : Subgroup H) : Subgroup H :=
  (pPrimeCore 2 X).map X.subtype

@[expose] def layerIn (X : Subgroup H) : Subgroup H :=
  (pLayer X 2).map X.subtype

@[expose] def conjClosure (T Y : Subgroup H) : Subgroup H :=
  ⨆ y ∈ Y, conjugate T y

@[expose] def IsoCorrSub (a : H) (J E L : Subgroup H) : Prop :=
  L ≤ normalizer (E : Set H) ∧ IsPComponent 2 (L.subgroupOf (normalizer (E : Set H))) ∧
    conjugate L a = L ∧ GSLit.fixedLayer J E ⊔ oddCoreIn L = L ∧
    GSLit.fixedLayer J E = layerIn (L ⊓ centralizer ({a} : Set H))

abbrev Wbar (B : Subgroup H) : Type _ :=
  ↥(normalizer (B : Set H)) ⧸ oddTwoCore ↥(normalizer (B : Set H))

abbrev wbarMk (B : Subgroup H) : ↥(normalizer (B : Set H)) →* Wbar B :=
  QuotientGroup.mk' (oddTwoCore ↥(normalizer (B : Set H)))

abbrev wbarImage (B Y : Subgroup H) : Subgroup (Wbar B) :=
  (Y.subgroupOf (normalizer (B : Set H))).map (wbarMk B)

structure Hyp52 (H : Type) [Group H] [Finite H] where
  a : H
  J : Subgroup H
  S : Subgroup H
  B : Subgroup H
  K : Subgroup H
  x : H
  kProper : Assembly.KProper Blueprint.Catalog H
  kGroup_normalizer : SectionRank.IsKGroupCat ↥(normalizer (B : Set H))
  normalizer_ne_top : normalizer (B : Set H) ≠ ⊤
  orderOf_a : orderOf a = 2
  J_le : J ≤ centralizer ({a} : Set H)
  isPComponent_J : IsPComponent 2 (J.subgroupOf (centralizer ({a} : Set H)))
  smallType : SmallType J
  S_le : S ≤ centralizer ({a} : Set H) ⊓ normalizer (J : Set H)
  S_sylow : ∃ R : Sylow 2 ↥(centralizer ({a} : Set H) ⊓ normalizer (J : Set H)),
    (R : Subgroup _) = S.subgroupOf (centralizer ({a} : Set H) ⊓ normalizer (J : Set H))
  B_le : B ≤ S ⊓ coreActionKernel J
  B_ne_bot : B ≠ ⊥
  a_mem_normalizer : a ∈ normalizer (B : Set H)
  isComponent_bar : wbarImage B (GSLit.fixedLayer J B) ≤
      centralizer ({wbarMk B ⟨a, a_mem_normalizer⟩} : Set (Wbar B)) ∧
    IsComponent ((wbarImage B (GSLit.fixedLayer J B)).subgroupOf
      (centralizer ({wbarMk B ⟨a, a_mem_normalizer⟩} : Set (Wbar B))))
  isStandard_bar : IsStandardSubgroup (wbarImage B (GSLit.fixedLayer J B))
  conjClosure_eq : conjClosure (GSLit.fixedLayer J B) (layerIn (normalizer (B : Set H))) =
    layerIn (normalizer (B : Set H))
  commutator_eq : ⁅layerIn (normalizer (B : Set H)), zpowers a⁆ =
    layerIn (normalizer (B : Set H))
  B_le_kernel : B ≤ normalizer (B : Set H) ⊓ coreActionKernel (layerIn (normalizer (B : Set H)))
  B_sylow_kernel : ∃ R : Sylow 2 ↥(normalizer (B : Set H) ⊓
      coreActionKernel (layerIn (normalizer (B : Set H)))),
    (R : Subgroup _) = B.subgroupOf
      (normalizer (B : Set H) ⊓ coreActionKernel (layerIn (normalizer (B : Set H))))
  isoCorr_of_lt : ∀ E : Subgroup H, E ≤ S ⊓ coreActionKernel J →
    (Nat.card B < Nat.card E ∨ (Nat.card E = Nat.card B ∧
      Nat.card ↥(S ⊓ normalizer (B : Set H)) < Nat.card ↥(S ⊓ normalizer (E : Set H)))) →
    ∃ L : Subgroup H, IsoCorrSub a J E L
  x_mem : x ∈ S
  inf_conjugate_x : B ⊓ conjugate B x = ⊥
  x_sq_mem : x ^ 2 ∈ S ⊓ coreActionKernel J ⊓ normalizer (B : Set H)
  sylow_layer : ∃ R : Subgroup H, R ≤ S ⊓ normalizer (B : Set H) ∧
    R ≤ layerIn (normalizer (B : Set H)) ⊓
      normalizer ((GSLit.fixedLayer J B ⊔ oddCoreIn (normalizer (B : Set H)) : Subgroup H) :
        Set H) ∧
    ∃ R' : Sylow 2 ↥(layerIn (normalizer (B : Set H)) ⊓
      normalizer ((GSLit.fixedLayer J B ⊔ oddCoreIn (normalizer (B : Set H)) : Subgroup H) :
        Set H)),
      (R' : Subgroup _) = R.subgroupOf (layerIn (normalizer (B : Set H)) ⊓
        normalizer ((GSLit.fixedLayer J B ⊔ oddCoreIn (normalizer (B : Set H)) : Subgroup H) :
          Set H))
  isPComponent_K : K ≤ normalizer (B : Set H) ∧
    IsPComponent 2 (K.subgroupOf (normalizer (B : Set H)))
  layer_eq_K : K ⊔ conjugate K a = layerIn (normalizer (B : Set H))
  type_K : GSRestricted (K ⧸ Open.fusionZStar K) ∨
    (conjugate K a ≠ K ∧ Nonempty (K ⧸ Open.fusionZStar K ≃* J ⧸ Open.fusionZStar J))

namespace Hyp52

variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

abbrev P : Subgroup H := h.S ⊓ coreActionKernel h.J

abbrev W : Subgroup H := normalizer (h.B : Set H)

abbrev Q : Subgroup H := h.S ⊓ normalizer (h.B : Set H)

abbrev T : Subgroup H := h.Q ⊓ h.P

abbrev D : Subgroup H := h.S ⊓ h.J

abbrev V : Subgroup H := layerIn (normalizer (h.B : Set H))

end Hyp52

structure Hyp59 (H : Type) [Group H] [Finite H] extends Hyp52 H where
  oddCore_eq_bot : pPrimeCore 2 H = ⊥
  x_cond : x ∈ toHyp52.P ⊓ normalizer (toHyp52.Q : Set H) ∨
    (toHyp52.P ≤ toHyp52.Q ∧ x ^ 2 = 1)

end CFSG.ComponentClassification.GSThmB

end

namespace CFSG.ComponentClassification.GSThmB.CF23Diag
open CFSG
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

public theorem _root_.CFSG.ComponentClassification.GSThmB.Six.a_mul_a_self : h.a * h.a = 1 := by rw [← pow_two, ← h.orderOf_a, pow_orderOf_eq_one]

end CFSG.ComponentClassification.GSThmB.CF23Diag

namespace CFSG.ComponentClassification.GSThmB
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem le_normalizer_layerIn_self (W : Subgroup X) :
    W ≤ normalizer ((layerIn W : Subgroup X) : Set X) := fun w hw => by
  have : (pLayer ↥W 2).Characteristic := CatalogueBPrimeJoin.pLayer_characteristic
  exact normalizer_le_normalizer_map_characteristic W (pLayer ↥W 2)
    (le_normalizer hw)

end CFSG.ComponentClassification.GSThmB

namespace CFSG.ComponentClassification.GSThmB.Six
open CFSG
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem conjugate_layerIn [Finite G] (Y : Subgroup G) (c : G) :
    conjugate (layerIn Y) c = layerIn (conjugate Y c) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set φ : G ≃* G := MulAut.conj c⁻¹ with hφ
  let ψ : ↥Y ≃* ↥(conjugate Y c) := Y.equivMapOfInjective φ.toMonoidHom φ.injective
  have hcomm : φ.toMonoidHom.comp Y.subtype = (conjugate Y c).subtype.comp ψ.toMonoidHom := by
    ext y
    rfl
  change ((pLayer Y 2).map Y.subtype).map φ.toMonoidHom =
    (pLayer (conjugate Y c) 2).map (conjugate Y c).subtype
  rw [map_map, hcomm, ← map_map, UnbalancedGS.FixedLayerPComponent.map_pLayer_mulEquiv 2 ψ]

end CFSG.ComponentClassification.GSThmB.Six

namespace CFSG.ComponentClassification.CatLeafProof.X10C
open CFSG
open Subgroup
open CFSG.ComponentClassification.GSThmB
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem le_layerIn_of_pComponent {Y J : Subgroup H} (hJY : J ≤ Y)
    (hJ : IsPComponent 2 (J.subgroupOf Y)) : J ≤ layerIn Y := by
  have h1 : J.subgroupOf Y ≤ pLayer Y 2 := le_sSup hJ
  have h2 := map_mono (f := Y.subtype) h1
  rwa [map_subgroupOf_eq_of_le hJY] at h2

end CFSG.ComponentClassification.CatLeafProof.X10C

namespace CFSG.ComponentClassification.CatFactsSmall.A10
open CFSG
open Subgroup
open CFSG.ComponentClassification.GSThmB
variable {A : Type*} [Group A] [Finite A]

omit [Finite A] in
public theorem exists_pow_mem_of_mem_oddTwoCore {x : A} (hx : x ∈ oddTwoCore A) :
    ∃ k : ℕ, x ^ 2 ^ k ∈ pPrimeCore 2 A := by
  obtain ⟨k, hk⟩ := pCore_isPGroup (p := 2) (G := A ⧸ pPrimeCore 2 A)
    ⟨QuotientGroup.mk' (pPrimeCore 2 A) x, hx⟩
  refine ⟨k, ?_⟩
  have h1 : (QuotientGroup.mk' (pPrimeCore 2 A) x) ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact h1

end CFSG.ComponentClassification.CatFactsSmall.A10

namespace CFSG.ComponentClassification.GSThmB.Hyp52
open CFSG
open Subgroup
open CFSG.ComponentClassification.UnbalancedLayer
variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

public theorem P_le_S : h.P ≤ h.S := inf_le_left

end CFSG.ComponentClassification.GSThmB.Hyp52

namespace CFSG.ComponentClassification.GSThmB.B5a
open CFSG
open Subgroup
open CFSG.ComponentClassification.UnbalancedLayer
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

public theorem _root_.CFSG.ComponentClassification.GSThmB.Hyp52.conj_mem_P' {s y : H} (hs : s ∈ h.S) (hy : y ∈ h.P) : s * y * s⁻¹ ∈ h.P := by
  obtain ⟨hyS, hyC⟩ := mem_inf.mp hy
  have hsJ : s⁻¹ ∈ normalizer (h.J : Set H) := (mem_inf.mp (h.S_le (inv_mem hs))).2
  have h1 := conj_mem_coreActionKernel hsJ hyC
  rw [inv_inv] at h1
  exact mem_inf.mpr ⟨mul_mem (mul_mem hs hyS) (inv_mem hs), h1⟩

end CFSG.ComponentClassification.GSThmB.B5a

namespace CFSG.ComponentClassification.GSThmB.B5a
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

public theorem _root_.CFSG.ComponentClassification.GSThmB.Hyp52.isPGroup_S_aux : IsPGroup 2 h.S := by
  obtain ⟨R, hR⟩ := h.S_sylow
  have h1 : IsPGroup 2 (h.S.subgroupOf (centralizer ({h.a} : Set H) ⊓
      normalizer (h.J : Set H))) := hR ▸ R.isPGroup
  have h2 := h1.map (centralizer ({h.a} : Set H) ⊓ normalizer (h.J : Set H)).subtype
  rwa [map_subgroupOf_eq_of_le h.S_le] at h2

end CFSG.ComponentClassification.GSThmB.B5a

namespace CFSG.ComponentClassification.GSThmB.B5a
open CFSG
open Subgroup
open CFSG.ComponentClassification.UnbalancedLayer
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] (h : Hyp52 H)

public theorem _root_.CFSG.ComponentClassification.GSThmB.Hyp52.B_le_T' : h.B ≤ h.T :=
  le_inf (le_inf (h.B_le.trans inf_le_left) le_normalizer) h.B_le

end CFSG.ComponentClassification.GSThmB.B5a

namespace CFSG.ComponentClassification.GSThmB.Hyp52
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] {h : Hyp52 H} (hC : h.P ⊓ centralizer (h.S : Set H) = zpowers h.a)

include hC in
public theorem _root_.CFSG.ComponentClassification.GSThmB.Six.comm_a {s : H} (hs : s ∈ h.S) : s * h.a = h.a * s :=
  mem_centralizer_iff.mp
    (mem_inf.mp (hC.symm ▸ mem_zpowers h.a : h.a ∈ h.P ⊓ centralizer (h.S : Set H))).2 s hs

end CFSG.ComponentClassification.GSThmB.Hyp52

namespace CFSG.ComponentClassification.GSThmB.Hyp52
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H] {h : Hyp52 H} (hC : h.P ⊓ centralizer (h.S : Set H) = zpowers h.a)

include hC in
public theorem _root_.CFSG.ComponentClassification.GSThmB.Six.a_mem_P : h.a ∈ h.P :=
  (mem_inf.mp (hC.symm ▸ mem_zpowers h.a : h.a ∈ h.P ⊓ centralizer (h.S : Set H))).1

end CFSG.ComponentClassification.GSThmB.Hyp52
