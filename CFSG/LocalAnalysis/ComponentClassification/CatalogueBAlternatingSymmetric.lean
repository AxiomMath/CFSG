module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.TwoComponents

public section

namespace CFSG.ComponentClassification.CatalogueBAlternating

theorem pComponent_perfect {G : Type*} [Group G] {p : ℕ} {L : Subgroup G}
    (hL : CFSG.IsPComponent p L) : Group.IsPerfect L := by
  obtain ⟨K, hK, hsubnormal, hmap, hminimal⟩ := hL
  let : Group.IsPerfect K := hK.1.1
  have hderivedNormal : (⁅L, L⁆.subgroupOf L).Normal := by
    have hnormal := (inferInstance : (⁅L, L⁆.subgroupOf (L ⊔ L)).Normal)
    have hsup : L ⊔ L = L := sup_idem L
    rw [hsup] at hnormal
    exact hnormal
  have hderivedSubnormal : ⁅L, L⁆.IsSubnormal :=
    .step _ L (Subgroup.commutator_le_self L) hsubnormal hderivedNormal
  have hderivedMap : ⁅L, L⁆.map (QuotientGroup.mk' (pPrimeCore p G)) = K := by
    rw [Subgroup.map_commutator, hmap]
    exact Subgroup.commutator_eq_self
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm (Subgroup.commutator_le_self L)
  by_contra hle
  have hlt : ⁅L, L⁆ < L := lt_of_le_of_ne (Subgroup.commutator_le_self L)
    (fun heq => hle (heq.symm.le))
  exact hminimal _ hlt hderivedSubnormal hderivedMap

theorem pComponent_nontrivial {G : Type*} [Group G] {p : ℕ} {L : Subgroup G}
    (hL : CFSG.IsPComponent p L) : Nontrivial L := by
  obtain ⟨K, hK, _, hmap, _⟩ := hL
  let : IsSimpleGroup (K ⧸ Subgroup.center K) := hK.1.2.1
  let : Nontrivial K := (QuotientGroup.mk'_surjective (Subgroup.center K)).nontrivial
  apply L.nontrivial_iff_ne_bot.mpr
  intro hbot
  rw [hbot, Subgroup.map_bot] at hmap
  exact K.nontrivial_iff_ne_bot.mp inferInstance hmap.symm

theorem quasisimple_iff_native {G : Type*} [Group G] :
    CFSG.IsQuasisimple G ↔ Open.IsQuasisimple G := by
  constructor
  · rintro ⟨hperfect, hsimple, _⟩
    exact ⟨hperfect.commutator_eq_top, hsimple⟩
  · intro hquasisimple
    let : Group.IsPerfect G := ⟨hquasisimple.1⟩
    let : Group.IsPerfect (G ⧸ Subgroup.center G) := inferInstance
    let : IsSimpleGroup (G ⧸ Subgroup.center G) := hquasisimple.2
    refine ⟨inferInstance, inferInstance, ?_⟩
    simpa only [isMulCommutative_iff, not_forall] using
      Group.IsPerfect.not_isMulCommutative (G ⧸ Subgroup.center G)

theorem perfect_le_alternating {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : Subgroup (Equiv.Perm Ω)) [Group.IsPerfect L] : L ≤ alternatingGroup Ω := by
  calc
    L = ⁅L, L⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ commutator (Equiv.Perm Ω) := Subgroup.commutator_mono le_top le_top
    _ ≤ alternatingGroup Ω := alternatingGroup.commutator_perm_le

theorem five_le_card_of_perfect_nontrivial {Ω : Type*} [Finite Ω]
    (L : Subgroup (Equiv.Perm Ω)) [Group.IsPerfect L] [Nontrivial L] :
    5 ≤ Nat.card Ω := by
  by_contra hsmall
  let : Group.IsSolvable (Equiv.Perm Ω) := Equiv.Perm.isSolvable (by omega)
  exact Group.IsPerfect.not_isSolvable L inferInstance

theorem symmetric_perfect_subnormal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : Subgroup (Equiv.Perm Ω)) [Group.IsPerfect L] [Nontrivial L]
    (hsubnormal : L.IsSubnormal) : 5 ≤ Nat.card Ω ∧ L = alternatingGroup Ω := by
  have hdegree := five_le_card_of_perfect_nontrivial L
  have hle := perfect_le_alternating L
  have hrestricted := hsubnormal.subgroupOf (K := alternatingGroup Ω)
  rcases hrestricted.eq_bot_or_top_of_isSimpleGroup (alternatingGroup.isSimpleGroup hdegree)
      with hbot | htop
  · have hLbot : L = ⊥ := by
      apply le_bot_iff.mp
      intro member hmember
      have hmem : (⟨member, hle hmember⟩ : alternatingGroup Ω) ∈
          L.subgroupOf (alternatingGroup Ω) := hmember
      rw [hbot] at hmem
      exact congrArg Subtype.val hmem
    exact (L.nontrivial_iff_ne_bot.mp inferInstance hLbot).elim
  · exact ⟨hdegree, le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)⟩

theorem alternating_quasisimple {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hdegree : 5 ≤ Nat.card Ω) : Open.IsQuasisimple (alternatingGroup Ω) := by
  let : IsSimpleGroup (alternatingGroup Ω) := alternatingGroup.isSimpleGroup hdegree
  let : Group.IsPerfect (alternatingGroup Ω) := ⟨commutator_alternatingGroup_eq_top hdegree⟩
  exact Quasisimple.simple_of_perfect _

theorem symmetric_pComponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} (L : Subgroup (Equiv.Perm Ω)) (hL : CFSG.IsPComponent p L) :
    5 ≤ Nat.card Ω ∧ L = alternatingGroup Ω ∧ CFSG.IsQuasisimple L := by
  let : Group.IsPerfect L := pComponent_perfect hL
  let : Nontrivial L := pComponent_nontrivial hL
  obtain ⟨hdegree, heq⟩ := symmetric_perfect_subnormal L hL.choose_spec.2.1
  refine ⟨hdegree, heq, quasisimple_iff_native.mpr ?_⟩
  exact Open.IsQuasisimple.of_mulEquiv (MulEquiv.subgroupCongr heq)
    (alternating_quasisimple hdegree)

theorem symmetric_twoComponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : Subgroup (Equiv.Perm Ω)) (hL : TwoComponents.IsTwoComponent L) :
    5 ≤ Nat.card Ω ∧ L = alternatingGroup Ω ∧ Open.IsQuasisimple L := by
  let : Group.IsPerfect L := ⟨TwoComponents.perfect hL⟩
  let : Nontrivial L := TwoComponents.nontrivial hL
  obtain ⟨hdegree, heq⟩ := symmetric_perfect_subnormal L
    (Open.IsSubnormal.mathlib hL.1 .top)
  exact ⟨hdegree, heq, Open.IsQuasisimple.of_mulEquiv (MulEquiv.subgroupCongr heq)
    (alternating_quasisimple hdegree)⟩

theorem symmetric_badSubgroup_eq_bot {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    TwoComponents.badSubgroup (Equiv.Perm Ω) = ⊥ := by
  apply le_bot_iff.mp
  apply sSup_le
  intro L hL
  exact (hL.2 (symmetric_twoComponent L hL.1).2.2).elim

theorem alternating_perfect_subnormal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : Subgroup (alternatingGroup Ω)) [Group.IsPerfect L] [Nontrivial L]
    (hsubnormal : L.IsSubnormal) : 5 ≤ Nat.card Ω ∧ L = ⊤ := by
  have hdegree : 5 ≤ Nat.card Ω := by
    by_contra hsmall
    let : Group.IsSolvable (alternatingGroup Ω) := alternatingGroup.isSolvable (by omega)
    exact Group.IsPerfect.not_isSolvable L inferInstance
  exact ⟨hdegree, (hsubnormal.eq_bot_or_top_of_isSimpleGroup
    (alternatingGroup.isSimpleGroup hdegree)).resolve_left
      (L.nontrivial_iff_ne_bot.mp inferInstance)⟩

theorem alternating_pComponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} (L : Subgroup (alternatingGroup Ω)) (hL : CFSG.IsPComponent p L) :
    5 ≤ Nat.card Ω ∧ L = ⊤ ∧ L.map (alternatingGroup Ω).subtype = alternatingGroup Ω ∧
      CFSG.IsQuasisimple L := by
  let : Group.IsPerfect L := pComponent_perfect hL
  let : Nontrivial L := pComponent_nontrivial hL
  obtain ⟨hdegree, heq⟩ := alternating_perfect_subnormal L hL.choose_spec.2.1
  refine ⟨hdegree, heq, ?_, quasisimple_iff_native.mpr ?_⟩
  · rw [heq, Subgroup.map_top, Subgroup.range_subtype]
  · exact Open.IsQuasisimple.of_mulEquiv ((MulEquiv.subgroupCongr heq).trans
      Subgroup.topEquiv) (alternating_quasisimple hdegree)

theorem alternating_twoComponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : Subgroup (alternatingGroup Ω)) (hL : TwoComponents.IsTwoComponent L) :
    5 ≤ Nat.card Ω ∧ L = ⊤ ∧ L.map (alternatingGroup Ω).subtype = alternatingGroup Ω ∧
      Open.IsQuasisimple L := by
  let : Group.IsPerfect L := ⟨TwoComponents.perfect hL⟩
  let : Nontrivial L := TwoComponents.nontrivial hL
  obtain ⟨hdegree, heq⟩ := alternating_perfect_subnormal L
    (Open.IsSubnormal.mathlib hL.1 .top)
  refine ⟨hdegree, heq, ?_, ?_⟩
  · rw [heq, Subgroup.map_top, Subgroup.range_subtype]
  · exact Open.IsQuasisimple.of_mulEquiv ((MulEquiv.subgroupCongr heq).trans
      Subgroup.topEquiv) (alternating_quasisimple hdegree)

theorem alternating_badSubgroup_eq_bot {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    TwoComponents.badSubgroup (alternatingGroup Ω) = ⊥ := by
  apply le_bot_iff.mp
  apply sSup_le
  intro L hL
  exact (hL.2 (alternating_twoComponent L hL.1).2.2.2).elim

end CFSG.ComponentClassification.CatalogueBAlternating

end

namespace CFSG.ComponentClassification.CatalogueBGeneralLinear

public theorem no_pComponent_of_solvable {G : Type*} [Group G] [Group.IsSolvable G]
    (p : ℕ) (L : Subgroup G) : ¬ CFSG.IsPComponent p L := by
  intro hL
  let : Group.IsPerfect L := CatalogueBAlternating.pComponent_perfect hL
  let : Nontrivial L := CatalogueBAlternating.pComponent_nontrivial hL
  exact Group.IsPerfect.not_isSolvable L inferInstance

end CFSG.ComponentClassification.CatalogueBGeneralLinear

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup

public theorem open_isSubnormal_of_isPComponent {X : Type*} [Group X] {C J : Subgroup X} (hJC : J ≤ C)
    (hJ : IsPComponent 2 (J.subgroupOf C)) : Open.IsSubnormal J C := by
  obtain ⟨-, -, hsub, -, -⟩ := hJ
  have h := Open.IsSubnormal.of_mathlib hsub
  have hmap : ∀ {H K : Subgroup ↥C}, Open.IsSubnormal H K →
      Open.IsSubnormal (H.map C.subtype) (K.map C.subtype) := by
    intro H K hHK
    induction hHK with
    | refl H => exact .refl _
    | @step H M K hHM hn _ ih =>
      refine .step (map_mono hHM) ?_ ih
      rw [normal_subgroupOf_iff (map_mono hHM)]
      rintro _ _ ⟨h, hh, rfl⟩ ⟨m, hm, rfl⟩
      exact ⟨m * h * m⁻¹, (normal_subgroupOf_iff hHM).mp hn h m hh hm, by simp⟩
  have h' := hmap h
  rwa [subgroupOf_map_subtype, inf_eq_left.mpr hJC, ← MonoidHom.range_eq_map,
    range_subtype] at h'

end CFSG.ComponentClassification.FooteLit

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011
open Subgroup
open CFSG
variable {G : Type} [Group G] [Finite G]

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011

namespace CFSG.StandardType

public theorem tpq_quasisimple_of_assembly {G : Type*} [Group G]
    (h : CFSG.Assembly.IsQuasisimple G) : CFSG.IsQuasisimple G :=
  ComponentClassification.CatalogueBAlternating.quasisimple_iff_native.mpr h

end CFSG.StandardType

namespace CFSG.ComponentClassification.UnbalancedCorr
open CFSG
open Subgroup
open scoped commutatorElement

public theorem pLayer_two_isPerfect (X : Type*) [Group X] : ⁅pLayer X 2, pLayer X 2⁆ = pLayer X 2 := by
  apply le_antisymm (commutator_le_self _)
  apply sSup_le
  intro M hM
  have : Group.IsPerfect M := CatalogueBAlternating.pComponent_perfect hM
  rw [← Subgroup.commutator_eq_self (H := M)]
  exact commutator_mono (le_sSup hM) (le_sSup hM)

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.ComponentClassification.GSThmB
open CFSG
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem open_isSubnormal_of_isPComponent' {C J : Subgroup X} (hJC : J ≤ C)
    (hJ : IsPComponent 2 (J.subgroupOf C)) : Open.IsSubnormal J C := by
  obtain ⟨-, -, hsub, -, -⟩ := hJ
  have h := Open.IsSubnormal.of_mathlib hsub
  have hmap : ∀ {H K : Subgroup ↥C}, Open.IsSubnormal H K →
      Open.IsSubnormal (H.map C.subtype) (K.map C.subtype) := by
    intro H K hHK
    induction hHK with
    | refl H => exact .refl _
    | @step H M K hHM hn _ ih =>
      refine .step (map_mono hHM) ?_ ih
      rw [normal_subgroupOf_iff (map_mono hHM)]
      rintro _ _ ⟨h, hh, rfl⟩ ⟨m, hm, rfl⟩
      exact ⟨m * h * m⁻¹, (normal_subgroupOf_iff hHM).mp hn h m hh hm, by simp⟩
  have h' := hmap h
  rwa [subgroupOf_map_subtype, inf_eq_left.mpr hJC, ← MonoidHom.range_eq_map,
    range_subtype] at h'

end CFSG.ComponentClassification.GSThmB

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.CFT
open Subgroup
open CFSG
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem ne_bot_of_pCompIn' {H E : Subgroup K} (h : IsPComponent 2 (E.subgroupOf H)) : E ≠ ⊥ := by
  intro hE
  have := CFSG.ComponentClassification.CatalogueBAlternating.pComponent_nontrivial h
  rw [hE, Subgroup.bot_subgroupOf] at this
  exact not_nontrivial_iff_subsingleton.2 inferInstance this

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.CFT

namespace CFSG.Quasithin.H13.KGAutCover

public theorem center_eq_pCore {X : Type*} [Group X] [Finite X] (hq : CFSG.IsQuasisimple X)
    (hS : IsSimpleGroup (X ⧸ CFSG.pCore 2 X)) : Subgroup.center X = CFSG.pCore 2 X := by
  have hq' : CFSG.Open.IsQuasisimple X := ⟨hq.1.commutator_eq_top, hq.2.1⟩
  have hle : CFSG.pCore 2 X ≤ Subgroup.center X := by
    rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq'
        (CFSG.pCore 2 X) with h | h
    · exact h
    · exfalso
      have hp : IsPGroup 2 (⊤ : Subgroup X) := h ▸ CFSG.pCore_isPGroup (p := 2) (G := X)
      have := (hp.of_equiv Subgroup.topEquiv).isNilpotent
      have : Group.IsPerfect X := hq.1
      have : Nontrivial X := CFSG.ComponentClassification.Quasisimple.nontrivial hq'
      exact Group.IsPerfect.not_isSolvable X inferInstance
  refine le_antisymm (fun z hz => ?_) hle
  have hZ : Subgroup.center (X ⧸ CFSG.pCore 2 X) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (X ⧸ CFSG.pCore 2 X)) with
      h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hq.2.2
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      apply hab
      have h1 : (QuotientGroup.mk x : X ⧸ CFSG.pCore 2 X) * QuotientGroup.mk y =
          QuotientGroup.mk y * QuotientGroup.mk x :=
        (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top (QuotientGroup.mk y :
          X ⧸ CFSG.pCore 2 X)) (QuotientGroup.mk x))
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h1
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      exact hle h1
  have h1 : (QuotientGroup.mk z : X ⧸ CFSG.pCore 2 X) ∈ Subgroup.center (X ⧸ CFSG.pCore 2 X) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hz g]
  rw [hZ, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at h1
  exact h1

end CFSG.Quasithin.H13.KGAutCover
