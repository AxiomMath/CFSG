module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.Basic
import Mathlib.GroupTheory.SchurZassenhaus

namespace CFSG
end CFSG
open CFSG

/-!
# Quotient permutation actions for Theorem SE

This file collects generic facts about quotienting a finite group by an odd
normal subgroup and about factoring a permutation action through its pointwise
kernel.
-/

namespace CFSG.BenderSuzuki

open PFchapter1section1

universe u v

/-- The pointwise kernel lies in every point stabilizer. -/
public theorem pointStabilizerCore_le_stabilizer
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    (omega : Omega) :
    pointStabilizerCore G Omega ≤ MulAction.stabilizer G omega := by
  intro g hg
  have hg_all : ∀ w : Omega, g ∈ MulAction.stabilizer G w := by
    simpa [pointStabilizerCore] using hg
  exact hg_all omega

/-- In particular, the pointwise kernel lies in the intersection of any two
point stabilizers. -/
public theorem pointStabilizerCore_le_inf_stabilizers
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    (omega₁ omega₂ : Omega) :
    pointStabilizerCore G Omega ≤
      MulAction.stabilizer G omega₁ ⊓ MulAction.stabilizer G omega₂ :=
  le_inf (pointStabilizerCore_le_stabilizer omega₁)
    (pointStabilizerCore_le_stabilizer omega₂)

/-- The permutation representation induced on the quotient by the pointwise
kernel. -/
@[expose] public def pointStabilizerCoreQuotientPermHom
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    [(pointStabilizerCore G Omega).Normal] :
    G ⧸ pointStabilizerCore G Omega →* Equiv.Perm Omega :=
  QuotientGroup.lift (pointStabilizerCore G Omega) (MulAction.toPermHom G Omega) (by
    intro g hg
    rw [← PFchapter1section1.proposition_4_c_pointStabilizerCore_eq_ker]
    exact hg)

/-- The canonical action of the quotient by the pointwise kernel. -/
@[reducible, expose] public def pointStabilizerCoreQuotientAction
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    [(pointStabilizerCore G Omega).Normal] :
    MulAction (G ⧸ pointStabilizerCore G Omega) Omega :=
  MulAction.compHom Omega pointStabilizerCoreQuotientPermHom

/-- The canonical quotient action agrees with the original action on quotient
representatives. -/
public theorem pointStabilizerCoreQuotientAction_mk_smul
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    [(pointStabilizerCore G Omega).Normal] (g : G) (omega : Omega) :
    @SMul.smul (G ⧸ pointStabilizerCore G Omega) Omega
        pointStabilizerCoreQuotientAction.toSMul
        (QuotientGroup.mk g) omega =
      g • omega := by
  change pointStabilizerCoreQuotientPermHom
      (QuotientGroup.mk g : G ⧸ pointStabilizerCore G Omega) omega = g • omega
  simp [pointStabilizerCoreQuotientPermHom, MulAction.toPermHom_apply]

/-- Double transitivity descends through the pointwise action kernel. -/
public theorem pointStabilizerCoreQuotientAction_twoPretransitive
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    (htwo : MulAction.IsMultiplyPretransitive G Omega 2) :
    letI : (pointStabilizerCore G Omega).Normal := pointStabilizerCore_normal
    letI : MulAction (G ⧸ pointStabilizerCore G Omega) Omega :=
      pointStabilizerCoreQuotientAction
    MulAction.IsMultiplyPretransitive
      (G ⧸ pointStabilizerCore G Omega) Omega 2 := by
  let : (pointStabilizerCore G Omega).Normal := pointStabilizerCore_normal
  let : MulAction (G ⧸ pointStabilizerCore G Omega) Omega :=
    pointStabilizerCoreQuotientAction
  rw [MulAction.is_two_pretransitive_iff] at htwo ⊢
  intro a b c d hab hcd
  obtain ⟨g, hgac, hgbd⟩ := htwo hab hcd
  refine ⟨QuotientGroup.mk g, ?_, ?_⟩
  · exact (pointStabilizerCoreQuotientAction_mk_smul g a).trans hgac
  · exact (pointStabilizerCoreQuotientAction_mk_smul g b).trans hgbd

/-- The canonical quotient action by the pointwise kernel is faithful. -/
public theorem faithfulSMul_pointStabilizerCoreQuotientAction
    {G : Type u} {Omega : Type v} [Group G] [MulAction G Omega]
    [(pointStabilizerCore G Omega).Normal] :
    @FaithfulSMul (G ⧸ pointStabilizerCore G Omega) Omega
      pointStabilizerCoreQuotientAction.toSMul :=
  PFchapter2.faithfulSMul_quotient_pointStabilizerCore
    pointStabilizerCoreQuotientAction
    pointStabilizerCoreQuotientAction_mk_smul

/-! ## Centralizers in quotients -/

/-- Orbit--stabilizer for the conjugation action, with the stabilizer written
as the ordinary element centralizer. -/
public theorem conjugacyOrbit_ncard_mul_centralizer_card
    {G : Type u} [Group G] [Finite G] (x : G) :
    (MulAction.orbit (ConjAct G) x).ncard *
        Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have h :=
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [← Nat.card_coe_set_eq,
    Subgroup.nat_card_centralizer_nat_card_stabilizer]
  simpa only [Nat.card_eq_fintype_card, ConjAct.card] using h

/-- `[IG; 9.16]`: the centralizer of the image of an element in a quotient
has cardinality at most that of the original element centralizer. -/
public theorem ig916_quotient_centralizer_card_le
    {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (x : G) :
    Nat.card
        (Subgroup.centralizer
          ({QuotientGroup.mk' N x} : Set (G ⧸ N))) ≤
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  classical
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let O : Set G := MulAction.orbit (ConjAct G) x
  let Obar : Set (G ⧸ N) :=
    MulAction.orbit (ConjAct (G ⧸ N)) (q x)
  have hOsubset : O ⊆ q ⁻¹' Obar := by
    intro y hy
    rw [ConjAct.mem_orbit_conjAct] at hy
    change q y ∈ MulAction.orbit (ConjAct (G ⧸ N)) (q x)
    rw [ConjAct.mem_orbit_conjAct]
    exact q.map_isConj hy
  have hOrbitLe : O.ncard ≤ Nat.card N * Obar.ncard := by
    calc
      O.ncard ≤ (q ⁻¹' Obar).ncard :=
        Set.ncard_le_ncard hOsubset
      _ = Nat.card N * Obar.ncard := by
        simpa [q] using QuotientGroup.card_preimage_mk N Obar
  have hGcard :
      O.ncard * Nat.card (Subgroup.centralizer ({x} : Set G)) =
        Nat.card G := by
    simpa [O] using conjugacyOrbit_ncard_mul_centralizer_card x
  have hQcard :
      Obar.ncard *
          Nat.card
            (Subgroup.centralizer ({q x} : Set (G ⧸ N))) =
        Nat.card (G ⧸ N) := by
    simpa [Obar] using
      conjugacyOrbit_ncard_mul_centralizer_card (q x)
  have hCardEq :
      (Nat.card N * Obar.ncard) *
          Nat.card
            (Subgroup.centralizer ({q x} : Set (G ⧸ N))) =
        O.ncard * Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    calc
      (Nat.card N * Obar.ncard) *
          Nat.card
            (Subgroup.centralizer ({q x} : Set (G ⧸ N))) =
          Nat.card N *
            (Obar.ncard *
              Nat.card
                (Subgroup.centralizer ({q x} : Set (G ⧸ N)))) := by
            ac_rfl
      _ = Nat.card N * Nat.card (G ⧸ N) := by rw [hQcard]
      _ = Nat.card G := by
        rw [← N.index_eq_card]
        exact N.card_mul_index
      _ = O.ncard * Nat.card (Subgroup.centralizer ({x} : Set G)) :=
        hGcard.symm
  have hMulLe :
      (Nat.card N * Obar.ncard) *
          Nat.card
            (Subgroup.centralizer ({q x} : Set (G ⧸ N))) ≤
        (Nat.card N * Obar.ncard) *
          Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    calc
      (Nat.card N * Obar.ncard) *
          Nat.card
            (Subgroup.centralizer ({q x} : Set (G ⧸ N))) =
          O.ncard * Nat.card (Subgroup.centralizer ({x} : Set G)) :=
        hCardEq
      _ ≤ (Nat.card N * Obar.ncard) *
          Nat.card (Subgroup.centralizer ({x} : Set G)) :=
        Nat.mul_le_mul_right _ hOrbitLe
  have hObarPos : 0 < Obar.ncard := by
    rw [Set.ncard_pos]
    exact ⟨q x, MulAction.mem_orbit_self (q x)⟩
  have hFactorPos : 0 < Nat.card N * Obar.ncard :=
    Nat.mul_pos Nat.card_pos hObarPos
  simpa [q] using Nat.le_of_mul_le_mul_left hMulLe hFactorPos

end CFSG.BenderSuzuki
