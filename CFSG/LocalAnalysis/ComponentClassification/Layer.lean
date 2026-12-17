module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.Defs
public import CFSG.GroupTheory.Fitting.WholeGroupConstruction
public import CFSG.LocalAnalysis.ComponentClassification.OddCore
public import CFSG.LocalAnalysis.ComponentClassification.LocalComponents

public section

open CFSG.Open

namespace CFSG.ComponentClassification.Layer

@[expose] noncomputable def subgroup (G : Type*) [Group G] : Subgroup G :=
  CFSG.WholeGroup.layerOf fun component : Subgroup G => IsComponentOf component ⊤

theorem subgroup.eq_sSup (G : Type*) [Group G] :
    subgroup G = sSup {component : Subgroup G | IsComponentOf component ⊤} :=
  rfl

attribute [eqns subgroup.eq_sSup] subgroup

theorem component_le {G : Type*} [Group G] {component : Subgroup G}
    (hcomponent : IsComponentOf component ⊤) : component ≤ subgroup G :=
  le_sSup hcomponent

theorem le_derived (G : Type*) [Group G] : subgroup G ≤ commutator G := by
  apply sSup_le
  intro component hcomponent
  let : Group.IsPerfect component := ⟨hcomponent.2.2.1⟩
  calc
    component = ⁅component, component⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ ⁅(⊤ : Subgroup G), ⊤⁆ := Subgroup.commutator_mono le_top le_top
    _ = commutator G := rfl

theorem normal_component {G : Type*} [Group G] [Finite G] {component : Subgroup G}
    (hcomponent : IsComponentOf component ⊤) :
    (component.subgroupOf (subgroup G)).Normal := by
  apply Subgroup.normal_subgroupOf_of_le_normalizer
  apply sSup_le
  intro other hother
  by_cases heq : other = component
  · rw [heq]
    exact Subgroup.le_normalizer
  · have hcommutes := LocalComponents.commute_of_ne other component hother hcomponent heq
    exact (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes).trans
      (Subgroup.centralizer_le_normalizer _)

theorem commutes_with_solvable_subnormal {G : Type*} [Group G] [Finite G]
    (solvableSubgroup : Subgroup G) (hsubnormal : IsSubnormal solvableSubgroup ⊤)
    [Group.IsSolvable solvableSubgroup] : ⁅subgroup G, solvableSubgroup⁆ = ⊥ := by
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
  apply sSup_le
  intro component hcomponent
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (LocalComponents.commutes_with_solvable_subnormal component solvableSubgroup
      hcomponent hsubnormal)

theorem map_le_of_equiv {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H) :
    (subgroup G).map equivalence.toMonoidHom ≤ subgroup H := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  intro component hcomponent
  exact Subgroup.map_le_iff_le_comap.mp
    (component_le ((LocalComponents.equiv_iff equivalence component).mpr hcomponent))

theorem equiv_invariant {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H) :
    (subgroup G).map equivalence.toMonoidHom = subgroup H := by
  apply le_antisymm (map_le_of_equiv equivalence)
  intro element hmem
  have hinverse := map_le_of_equiv equivalence.symm
    (Subgroup.mem_map_of_mem equivalence.symm.toMonoidHom hmem)
  exact ⟨equivalence.symm element, hinverse, equivalence.apply_symm_apply element⟩

theorem characteristic (G : Type*) [Group G] : (subgroup G).Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro automorphism
  exact equiv_invariant automorphism

theorem normal (G : Type*) [Group G] : (subgroup G).Normal := by
  let : (subgroup G).Characteristic := characteristic G
  infer_instance

theorem perfect (G : Type*) [Group G] : Group.IsPerfect (subgroup G) := by
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm (Subgroup.commutator_le_self _) _
  apply sSup_le
  intro component hcomponent
  let : Group.IsPerfect component := ⟨hcomponent.2.2.1⟩
  rw [← Subgroup.commutator_eq_self (H := component)]
  exact Subgroup.commutator_mono (component_le hcomponent) (component_le hcomponent)

theorem layer_top (G : Type*) [Group G] : subgroup (subgroup G) = ⊤ := by
  have hbound : subgroup G ≤ (subgroup (subgroup G)).map (subgroup G).subtype := by
    apply sSup_le
    intro component hcomponent
    have hle := component_le hcomponent
    rw [← Subgroup.map_subgroupOf_eq_of_le hle]
    exact Subgroup.map_mono (component_le (LocalComponents.of_overgroup hcomponent hle))
  apply top_unique
  intro member _
  obtain ⟨lift, hlift, heq⟩ := Subgroup.mem_map.mp (hbound member.property)
  have hidentical : lift = member := Subtype.ext heq
  rwa [hidentical] at hlift

end CFSG.ComponentClassification.Layer

end

namespace CFSG.Quasithin.H13.I1277
open CFSG.Open

public theorem pcore_isPGroup {G : Type} [Group G] (H : Subgroup G) : IsPGroup 2 ↥(pCoreOf 2 H) := by
  unfold pCoreOf
  have hN : IsPGroup 2 ↥(CFSG.pCore 2 ↥H) := CFSG.pCore_isPGroup
  exact hN.map H.subtype

end CFSG.Quasithin.H13.I1277

namespace CFSG.Quasithin.H13.K1262Two
open CFSG.Open
open Subgroup
variable {X : Type} [Group X]

end CFSG.Quasithin.H13.K1262Two

namespace CFSG.ClassicalInvolution.Balance
open CFSG.Open
open CFSG.ComponentClassification
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem layer_eq_sup_sSup {Q : Subgroup X} (hQ : IsComponentOf Q ⊤) :
    Layer.subgroup X = Q ⊔ sSup {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q} := by
  have hset : {R : Subgroup X | IsComponentOf R ⊤} =
      insert Q {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q} := by
    ext R
    by_cases hRQ : R = Q
    · subst hRQ
      simp [hQ]
    · simp [hRQ]
  rw [Layer.subgroup, hset, sSup_insert]

end CFSG.ClassicalInvolution.Balance

namespace CFSG.QuasithinUnique.I32
open CFSG.ComponentClassification
variable {Y : Type*} [Group Y] [Finite Y]

public theorem _root_.CFSG.ClassicalInvolution.layer_le_normalizer_of_isComponentOf {K : Subgroup Y} (hK : CFSG.Open.IsComponentOf K ⊤) :
    Layer.subgroup Y ≤ Subgroup.normalizer (K : Set Y) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (Layer.component_le hK)).mp
    (Layer.normal_component hK)

end CFSG.QuasithinUnique.I32

namespace CFSG.RankThree.PartTwo.Late
open CFSG
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Late

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

public theorem nf5_comp_le_centralizer_pCore {L : Subgroup Y} (hL : IsComponentOf L ⊤) :
    L ≤ Subgroup.centralizer (CFSG.pCore 5 Y : Set Y) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hRn : (CFSG.pCore 5 Y).Normal := CFSG.pCore_normal
  have : Group.IsNilpotent (CFSG.pCore 5 Y) := (CFSG.pCore_isPGroup (p := 5)).isNilpotent
  have : Group.IsSolvable (CFSG.pCore 5 Y) := inferInstance
  have hsub : IsSubnormal (CFSG.pCore 5 Y) ⊤ :=
    IsSubnormal.of_mathlib hRn.isSubnormal
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (CFSG.ComponentClassification.LocalComponents.commutes_with_solvable_subnormal L
      (CFSG.pCore 5 Y) hL hsub)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input134

public theorem _root_.CFSG.ASVolI.burnsideI25b_pCoreOf_isPGroup {G : Type} [Group G] (p : ℕ) (C : Subgroup G) :
    IsPGroup p ↥(CFSG.Open.pCoreOf p C) := by
  unfold CFSG.Open.pCoreOf
  exact (CFSG.pCore_isPGroup (p := p) (G := ↥C)).map C.subtype

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input134

namespace CFSG.Quasithin.L3Aut

public theorem pCore_le_center_of_quasisimple {Γ : Type*} [Group Γ] [Finite Γ]
    (hq : CFSG.Open.IsQuasisimple Γ) : CFSG.pCore 2 Γ ≤ Subgroup.center Γ := by
  obtain ⟨hcomm, hsimple⟩ := hq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := CFSG.pCore 2 Γ
  set π := QuotientGroup.mk' (Subgroup.center Γ)
  have hnorm : (N.map π).Normal :=
    Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  rcases hsimple.eq_bot_or_eq_top_of_normal (N.map π) with h | h
  · intro x hx
    have hmem : π x ∈ N.map π := ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff x).mp hmem
  · exfalso
    have h2 : IsPGroup 2 (Γ ⧸ Subgroup.center Γ) := by
      intro y
      have hy : y ∈ N.map π := h ▸ Subgroup.mem_top y
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨n, hn⟩ := CFSG.pCore_isPGroup (p := 2) (G := Γ) ⟨x, hx⟩
      refine ⟨n, ?_⟩
      have hx1 : x ^ 2 ^ n = 1 := congrArg Subtype.val hn
      rw [← map_pow, hx1, map_one]
    have : Group.IsPerfect Γ := ⟨hcomm⟩
    have := hsimple.toNontrivial
    exact Group.IsPerfect.not_isNilpotent (Γ ⧸ Subgroup.center Γ) h2.isNilpotent

end CFSG.Quasithin.L3Aut

namespace CFSG.HardMathSupport.Solomon.LocalBalance

public theorem pCore_le_center_of_isQuasisimple {p : ℕ} (hp : p.Prime) {Q : Type*} [Group Q] [Finite Q]
    (hQ : CFSG.Open.IsQuasisimple Q) : CFSG.pCore p Q ≤ Subgroup.center Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : IsSimpleGroup (Q ⧸ Subgroup.center Q) := hQ.2
  have hnab := CFSG.ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian Q hQ
  have hmap : ((CFSG.pCore p Q).map (QuotientGroup.mk' (Subgroup.center Q))).Normal :=
    (CFSG.pCore_normal (p := p) (G := Q)).map _ (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    ((CFSG.pCore p Q).map (QuotientGroup.mk' (Subgroup.center Q))) with h | h
  · intro n hn
    have : QuotientGroup.mk' (Subgroup.center Q) n ∈
        (CFSG.pCore p Q).map (QuotientGroup.mk' (Subgroup.center Q)) := ⟨n, hn, rfl⟩
    rw [h, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    exact this
  · exfalso
    have hpg := IsPGroup.map (CFSG.pCore_isPGroup (p := p) (G := Q)) (QuotientGroup.mk' (Subgroup.center Q))
    rw [h] at hpg
    have hpq : IsPGroup p (Q ⧸ Subgroup.center Q) := hpg.of_equiv Subgroup.topEquiv
    have hnil : Group.IsNilpotent (Q ⧸ Subgroup.center Q) := hpq.isNilpotent
    have hctr : Subgroup.center (Q ⧸ Subgroup.center Q) = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (Q ⧸ Subgroup.center Q))).resolve_left
        (Group.IsNilpotent.center_ne_bot _)
    obtain ⟨a, b, hab⟩ := hnab
    exact hab ((Subgroup.mem_center_iff.mp (hctr ▸ Subgroup.mem_top a)) b).symm

end CFSG.HardMathSupport.Solomon.LocalBalance
