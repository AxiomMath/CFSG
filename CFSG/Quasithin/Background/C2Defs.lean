
module

public import CFSG.Quasithin.Background.C1Basic
public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.Background.A3StructureDefs

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique

section Series

variable {G : Type*} [Group G]

@[expose] def preimageModTwoCore (H : Subgroup G) (P : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)) :
    Subgroup G :=
  (P.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥H))).map H.subtype

@[expose] def oTwoFIn (H : Subgroup G) : Subgroup G :=
  preimageModTwoCore H (CFSG.fittingSubgroup (↥H ⧸ CFSG.pCore 2 ↥H))

@[expose] def oTwoFstarIn (H : Subgroup G) : Subgroup G :=
  preimageModTwoCore H (CFSG.generalizedFitting (↥H ⧸ CFSG.pCore 2 ↥H))

@[expose] def oTwoEIn (H : Subgroup G) : Subgroup G :=
  preimageModTwoCore H (CFSG.layer (↥H ⧸ CFSG.pCore 2 ↥H))

@[expose] def oTwoZIn (L : Subgroup G) : Subgroup G :=
  preimageModTwoCore L (Subgroup.center (↥L ⧸ CFSG.pCore 2 ↥L))

@[expose] def oTwoThreeIn (H : Subgroup G) : Subgroup G :=
  preimageModTwoCore H (CFSG.pCore 3 (↥H ⧸ CFSG.pCore 2 ↥H))

@[expose] def conjByElt (t : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj t).toMonoidHom

theorem mem_conjByElt {t x : G} {K : Subgroup G} : x ∈ conjByElt t K ↔ t⁻¹ * x * t ∈ K := by
  unfold conjByElt
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

@[expose] def IsBorelOfBlock (L B : Subgroup G) : Prop :=
  if Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) = 3 then B ≤ pCoreOf 2 L
  else ∃ S : Subgroup G, IsSylowTwoOf S L ∧
    B ⊔ pCoreOf 2 L = L ⊓ Subgroup.normalizer (S : Set G)

end Series

section Hypotheses

variable {G : Type} [Group G] [Finite G]

@[expose] def IsSQTKIn (H : Subgroup G) : Prop := SQTKGroup ↥H

structure HypC23 (H R M : Subgroup G) : Prop where
  sqtk : IsSQTKIn H
  radical : IsTwoRadicalIn H R
  le : M ≤ H
  cgs : cgsIn H R ≤ M
  sylow : IsSylowTwoOf R (conjClosure R M)

structure HypC28 (H R M L V : Subgroup G) : Prop where
  sqtk : IsSQTKIn H
  pgroup : IsPGroup 2 R
  le_M : R ≤ M
  le_H : M ≤ H
  charTwo : CharTwo M
  pCore_ne : pCoreOf 2 H ≠ ⊥
  comp : L ∈ cComp M
  sylow : IsSylowTwoOf R
    (centralizerSection M (conjClosure L M) (pCoreOf 2 (conjClosure L M)))
  cgs : cgsIn H R ≤ M
  V_le : V ≤ conjClosure L M
  V_ne : V ≠ ⊥
  V_elem : IsElemAbelian 2 V
  V_comm : ⁅V, conjClosure L M⁆ = V
  V_center : V ≤ centerOf (pCoreOf 2 (conjClosure L M ⊔ R))
  V_norm : H ⊓ Subgroup.normalizer (V : Set G) ≤ M

end Hypotheses

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13.L139
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.GoldMLA.conjByElt_mul' (a b : G) (X : Subgroup G) :
    conjByElt (a * b) X = conjByElt a (conjByElt b X) := by
  unfold conjByElt
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.Quasithin.H13.L139

namespace CFSG.Quasithin.C2Eleven
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjByElt_one (K : Subgroup G) : conjByElt 1 K = K := by
  ext x
  rw [mem_conjByElt]
  simp

end CFSG.Quasithin.C2Eleven

namespace CFSG.Quasithin.C24Pf
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjByElt_inv_conjByElt (x : G) (L : Subgroup G) :
    conjByElt x⁻¹ (conjByElt x L) = L := by
  ext y
  rw [mem_conjByElt, mem_conjByElt]
  simp [mul_assoc]

end CFSG.Quasithin.C24Pf

namespace CFSG.Quasithin
variable {G : Type} [Group G]

public theorem mem_normalizer_of_conjByElt_eq_aux {y : G} {L : Subgroup G}
    (h : conjByElt y L = L) : y ∈ Subgroup.normalizer (L : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mpr h

end CFSG.Quasithin

namespace CFSG.Quasithin.C2ThirteenStep
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem oTwoFstarIn_le (H : Subgroup G) : oTwoFstarIn H ≤ H := Subgroup.map_subtype_le _

end CFSG.Quasithin.C2ThirteenStep

namespace CFSG.Quasithin
open CFSG.Open
open scoped Pointwise commutatorElement
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 1000000
variable {G : Type} [Group G]

public theorem isElemAbelian_conjByElt_aux {V : Subgroup G} (hV : IsElemAbelian 2 V) (a : G) :
    IsElemAbelian 2 (conjByElt a V) := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨x, u, hu, rfl⟩ := x
    obtain ⟨y, v, hv, rfl⟩ := y
    apply Subtype.ext
    have h := congrArg Subtype.val (hV.1.is_comm.comm (⟨u, hu⟩ : V) ⟨v, hv⟩)
    change (a * u * a⁻¹) * (a * v * a⁻¹) = (a * v * a⁻¹) * (a * u * a⁻¹)
    have h' : u * v = v * u := h
    calc (a * u * a⁻¹) * (a * v * a⁻¹) = a * (u * v) * a⁻¹ := by group
      _ = a * (v * u) * a⁻¹ := by rw [h']
      _ = (a * v * a⁻¹) * (a * u * a⁻¹) := by group
  · obtain ⟨u, hu, rfl⟩ := hx
    have h := hV.2 u hu
    change (a * u * a⁻¹) ^ 2 = 1
    rw [conj_pow, h]
    group

end CFSG.Quasithin

namespace CFSG.Quasithin.S15221
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.oTwoZIn_le_self (Y : Subgroup G) : oTwoZIn Y ≤ Y := by
  unfold oTwoZIn preimageModTwoCore
  exact Subgroup.map_subtype_le _

end CFSG.Quasithin.S15221

namespace CFSG.Quasithin.C116Two
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem card_conjByElt (a : G) (K : Subgroup G) :
    Nat.card ↥(conjByElt a K) = Nat.card ↥K := by
  have hinj : Function.Injective (MulAut.conj a).toMonoidHom := (MulAut.conj a).injective
  unfold conjByElt
  exact Subgroup.card_map_of_injective hinj

end CFSG.Quasithin.C116Two
