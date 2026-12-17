module

public import CFSG.LocalAnalysis.ComponentClassification.SolvableRadical
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
import CFSG.Mathlib.GroupTheory.Nilpotent
import CFSG.Shared.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core

public section

namespace CFSG.ComponentClassification.Fitting

@[expose] noncomputable def subgroup (G : Type*) [Group G] : Subgroup G :=
  CFSG.fittingSubgroup G

theorem subgroup.eq_sSup (G : Type*) [Group G] :
    subgroup G = sSup {candidate : Subgroup G | candidate.Normal ∧ Group.IsNilpotent candidate} :=
  rfl

attribute [eqns subgroup.eq_sSup] subgroup

theorem normal (G : Type*) [Group G] : (subgroup G).Normal :=
  Subgroup.sSup_normal _ (fun _ hcandidate => hcandidate.1)

theorem maximal {G : Type*} [Group G] (candidate : Subgroup G) [candidate.Normal]
    [Group.IsNilpotent candidate] : candidate ≤ subgroup G :=
  le_sSup ⟨inferInstance, inferInstance⟩

theorem le_radical (G : Type*) [Group G] : subgroup G ≤ SolvableRadical.subgroup G := by
  apply sSup_le
  intro candidate hcandidate
  let : candidate.Normal := hcandidate.1
  let : Group.IsNilpotent candidate := hcandidate.2
  exact SolvableRadical.maximal candidate

theorem solvable (G : Type*) [Group G] [Finite G] : Group.IsSolvable (subgroup G) := by
  let : Group.IsSolvable (SolvableRadical.subgroup G) := SolvableRadical.solvable G
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (le_radical G))

theorem characteristic (G : Type*) [Group G] : (subgroup G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro automorphism
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  intro candidate hcandidate
  let : candidate.Normal := hcandidate.1
  let : Group.IsNilpotent candidate := hcandidate.2
  let : (candidate.map automorphism.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance automorphism.toMonoidHom automorphism.surjective
  let : Group.IsNilpotent (candidate.map automorphism.toMonoidHom) :=
    (Group.isNilpotent_congr (automorphism.subgroupMap candidate)).mp inferInstance
  exact Subgroup.map_le_iff_le_comap.mp (maximal (candidate.map automorphism.toMonoidHom))

theorem solvable_normal_central_of_nilpotent_normal_central {G : Type*} [Group G]
    (hnilpotent : ∀ candidate : Subgroup G, candidate.Normal → Group.IsNilpotent candidate →
      candidate ≤ Subgroup.center G)
    (solvableNormal : Subgroup G) [solvableNormal.Normal] [Group.IsSolvable solvableNormal] :
    solvableNormal ≤ Subgroup.center G := by
  have hdescend : ∀ stage : ℕ, (Subgroup.derivedSeries solvableNormal stage).map solvableNormal.subtype ≤
      Subgroup.center G → solvableNormal ≤ Subgroup.center G := by
    intro stage
    induction stage with
    | zero =>
        intro hcentral member hmember
        apply hcentral
        rw [Subgroup.derivedSeries_zero]
        exact Subgroup.mem_map.mpr ⟨⟨member, hmember⟩, Subgroup.mem_top _, rfl⟩
    | succ stage hinduction =>
        intro hcentral
        let image := (Subgroup.derivedSeries solvableNormal stage).map solvableNormal.subtype
        let : image.Normal := ConjAct.normal_of_characteristic_of_normal
        have hderived : ⁅image, image⁆ ≤ Subgroup.center G := by
          rw [← Subgroup.map_commutator, ← Subgroup.derivedSeries_succ]
          exact hcentral
        exact hinduction (hnilpotent image inferInstance
          (nilpotent_of_ambient_commutator_le_center image hderived))
  obtain ⟨stage, hbot⟩ := Group.IsSolvable.solvable (G := solvableNormal)
  apply hdescend stage
  rw [hbot, Subgroup.map_bot]
  exact bot_le

theorem radical_le_center_of_fitting_le_center {G : Type*} [Group G] [Finite G]
    (hcentral : subgroup G ≤ Subgroup.center G) :
    SolvableRadical.subgroup G ≤ Subgroup.center G := by
  let : (SolvableRadical.subgroup G).Normal := SolvableRadical.normal G
  let : Group.IsSolvable (SolvableRadical.subgroup G) := SolvableRadical.solvable G
  apply solvable_normal_central_of_nilpotent_normal_central _ (SolvableRadical.subgroup G)
  intro candidate hnormal hnilpotent
  let : candidate.Normal := hnormal
  let : Group.IsNilpotent candidate := hnilpotent
  exact (maximal candidate).trans hcentral

theorem solvable_normal_centralizing_fitting_le {G : Type*} [Group G]
    (solvableNormal : Subgroup G) [solvableNormal.Normal] [Group.IsSolvable solvableNormal]
    (hcommutes : ⁅solvableNormal, subgroup G⁆ = ⊥) : solvableNormal ≤ subgroup G := by
  have hdescend : ∀ stage : ℕ, (Subgroup.derivedSeries solvableNormal stage).map solvableNormal.subtype ≤
      subgroup G → solvableNormal ≤ subgroup G := by
    intro stage
    induction stage with
    | zero =>
        intro hle member hmember
        apply hle
        rw [Subgroup.derivedSeries_zero]
        exact Subgroup.mem_map.mpr ⟨⟨member, hmember⟩, Subgroup.mem_top _, rfl⟩
    | succ stage hinduction =>
        intro hle
        let image := (Subgroup.derivedSeries solvableNormal stage).map solvableNormal.subtype
        let : image.Normal := ConjAct.normal_of_characteristic_of_normal
        have hderived : ⁅image, image⁆ ≤ subgroup G := by
          rw [← Subgroup.map_commutator, ← Subgroup.derivedSeries_succ]
          exact hle
        have hintrinsic : commutator image ≤ Subgroup.center image := by
          intro member hmember
          have hmem : member.val ∈ subgroup G := hderived
            (Subgroup.map_subtype_commutator image ▸ Subgroup.mem_map_of_mem image.subtype hmember)
          apply Subgroup.mem_center_iff.mpr
          intro other
          have hother : other.val ∈ solvableNormal :=
            Subgroup.map_subtype_le _ other.property
          exact Subtype.ext (Subgroup.mem_centralizer_iff.mp
            (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes hother) member.val hmem).symm
        let : Group.IsNilpotent image := nilpotent_of_commutator_le_center hintrinsic
        exact hinduction (maximal image)
  obtain ⟨stage, hbot⟩ := Group.IsSolvable.solvable (G := solvableNormal)
  apply hdescend stage
  rw [hbot, Subgroup.map_bot]
  exact bot_le

end CFSG.ComponentClassification.Fitting

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo

namespace CFSG.Quasithin.St84

public theorem _root_.CFSG.StandardType.SporadicShape.l937z_suu_map_pCoreOf_subgroupOf {G : Type*} [Group G] {K E : Subgroup G} (hKE : K ≤ E) :
    (CFSG.Open.pCoreOf 2 (K.subgroupOf E)).map E.subtype = CFSG.Open.pCoreOf 2 K := by
  show ((CFSG.pCore 2 ↥(K.subgroupOf E)).map (K.subgroupOf E).subtype).map E.subtype =
    (CFSG.pCore 2 ↥K).map K.subtype
  rw [Subgroup.map_map]
  have hcomp : E.subtype.comp (K.subgroupOf E).subtype =
      K.subtype.comp (Subgroup.subgroupOfEquivOfLe hKE).toMonoidHom := by
    ext x; rfl
  rw [hcomp, ← Subgroup.map_map, CFSG.pCore_map_iso]

end CFSG.Quasithin.St84

namespace CFSG.Quasithin.B5

public theorem fitting_map_le {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (CFSG.ComponentClassification.Fitting.subgroup G).map e.toMonoidHom ≤
      CFSG.ComponentClassification.Fitting.subgroup H := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  intro c hc
  have : c.Normal := hc.1
  have : Group.IsNilpotent c := hc.2
  have : (c.map e.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have : Group.IsNilpotent (c.map e.toMonoidHom) :=
    (Group.isNilpotent_congr (e.subgroupMap c)).mp inferInstance
  exact Subgroup.map_le_iff_le_comap.mp
    (CFSG.ComponentClassification.Fitting.maximal (c.map e.toMonoidHom))

end CFSG.Quasithin.B5

namespace CFSG.CGT.PushingUpLit.ThmOne
open CFSG
open scoped commutatorElement
variable {L : Type*} [Group L] [Finite L]

end CFSG.CGT.PushingUpLit.ThmOne

namespace CFSG.LocalAnalysis.RankThreeUC.S15.O1218Proof
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isTwoLocal_normalizer_pCoreOf {H : Subgroup G} (h : pCoreOf 2 H ≠ ⊥) :
    IsTwoLocal (Subgroup.normalizer (pCoreOf 2 H : Set G)) ∧
      H ≤ Subgroup.normalizer (pCoreOf 2 H : Set G) := by
  refine ⟨⟨pCoreOf 2 H, h, (CFSG.pCore_isPGroup (p := 2) (G := ↥H)).map H.subtype, rfl⟩, ?_⟩
  have hN : ((pCoreOf 2 H).subgroupOf H).Normal := by
    have : (pCoreOf 2 H).subgroupOf H = CFSG.pCore 2 H :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    rw [this]
    exact CFSG.pCore_normal (p := 2) (G := ↥H)
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le _)).mp hN

end CFSG.LocalAnalysis.RankThreeUC.S15.O1218Proof

namespace CFSG.StandardType.RCKC1
open CFSG.Open

end CFSG.StandardType.RCKC1

namespace CFSG.CGT.PushingUpLit.ThmOne
open CFSG
open scoped commutatorElement
variable {L : Type*} [Group L]

variable (L) in
public theorem pCore_quotient_by_pCore_eq_bot (p : ℕ) : pCore p (L ⧸ pCore p L) = ⊥ := by
  set N : Subgroup L := pCore p L with hN
  set K : Subgroup L := (pCore p (L ⧸ N)).comap (QuotientGroup.mk' N) with hK
  have hKp : IsPGroup p K := by
    rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := (pCore_isPGroup (G := L ⧸ N) (p := p)) ⟨_, hk⟩
    have h1 : k ^ p ^ a ∈ N := by
      have := congrArg Subtype.val ha
      simp only [Subgroup.coe_pow, Subgroup.coe_one] at this
      rwa [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    obtain ⟨b, hb⟩ := (pCore_isPGroup (G := L) (p := p)) ⟨_, h1⟩
    refine ⟨a + b, Subtype.ext ?_⟩
    have := congrArg Subtype.val hb
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [pow_add, pow_mul]
    exact this
  have hKN : K ≤ N := le_sSup ⟨inferInstance, hKp⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hKN hx

end CFSG.CGT.PushingUpLit.ThmOne

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open scoped Pointwise commutatorElement

public theorem pCore_range_eq_bot_of_irreducible_aux {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] {G : Type*} [Group G]
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) {d : ℕ}
    (hV : Nat.card V = 2 ^ d) (hd : 1 ≤ d)
    (hirr : ∀ W : Submodule (ZMod 2) V,
      (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    pCore 2 ρ.range = ⊥ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set P := pCore 2 ρ.range with hPdef
  let W : Submodule (ZMod 2) V :=
    { carrier := {v | ∀ g ∈ P, ((g : ρ.range) : V ≃ₗ[ZMod 2] V) v = v}
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c v hv g hg => by rw [map_smul, hv g hg] }
  have hWinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g' w hw g hg
    have hconj : (⟨ρ g', g', rfl⟩ : ρ.range)⁻¹ * g * ⟨ρ g', g', rfl⟩ ∈ P := by
      have := (CFSG.pCore_normal (p := 2) (G := ρ.range)).conj_mem g hg
        (⟨ρ g', g', rfl⟩ : ρ.range)⁻¹
      simpa using this
    have h := hw _ hconj
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp] at h
    have h' := congrArg (ρ g') h
    rw [← mul_apply_eq_comp, mul_inv_cancel] at h'
    exact h'
  have hWne : W ≠ ⊥ := by
    have hmod := IsPGroup.card_modEq_card_fixedPoints
      (CFSG.pCore_isPGroup (p := 2) (G := ρ.range)) V
    rw [hV] at hmod
    have h0 : (0 : V) ∈ MulAction.fixedPoints P V := fun g => smul_zero _
    have hpos : 0 < Nat.card (MulAction.fixedPoints P V) :=
      Nat.card_pos_iff.2 ⟨⟨_, h0⟩, inferInstance⟩
    have heven : 2 ∣ Nat.card (MulAction.fixedPoints P V) := by
      have h1 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      exact (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 h1)))
    have h2 : 1 < Nat.card (MulAction.fixedPoints P V) := by
      obtain ⟨k, hk⟩ := heven
      omega
    have := Finite.one_lt_card_iff_nontrivial.1 h2
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (⟨0, h0⟩ : ↥(MulAction.fixedPoints P V))
    intro hbot
    have hvW : v ∈ W := fun g hg => hv ⟨g, hg⟩
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv0 (Subtype.ext hvW)
  rcases hirr W hWinv with h | h
  · exact absurd h hWne
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hv : v ∈ W := h ▸ Submodule.mem_top
  exact hv g hg

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma s16c1_conj_mem_pCoreOf {L : Subgroup G} {l : G} (hl : l ∈ L) :
    ∀ o ∈ pCoreOf 2 L, l * o * l⁻¹ ∈ pCoreOf 2 L := by
  intro o ho
  simp only [pCoreOf, Subgroup.mem_map] at ho ⊢
  obtain ⟨n, hn, rfl⟩ := ho
  exact ⟨⟨l, hl⟩ * n * ⟨l, hl⟩⁻¹,
    (CFSG.pCore_normal (p := 2) (G := ↥L)).conj_mem n hn ⟨l, hl⟩, by simp⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.ComponentClassification.FittingNilpotence

public theorem _root_.CFSG.Quasithin.G23Type.Ctx.fitting_map_equiv {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H) :
    (Fitting.subgroup G).map equivalence.toMonoidHom = Fitting.subgroup H := by
  apply le_antisymm (Quasithin.B5.fitting_map_le equivalence)
  intro member hmember
  have hinverse := Quasithin.B5.fitting_map_le equivalence.symm
    (Subgroup.mem_map_of_mem equivalence.symm.toMonoidHom hmember)
  exact ⟨equivalence.symm member, hinverse, equivalence.apply_symm_apply member⟩

end CFSG.ComponentClassification.FittingNilpotence

namespace CFSG.CGT.PushingUpLit.ThmOne
open CFSG
open scoped commutatorElement
variable {L : Type*} [Group L] [Finite L]

public theorem eq_one_of_mem_fittingSubgroup_of_pow (h2 : pCore 2 L = ⊥) {c : L}
    (hc : c ∈ fittingSubgroup L) {k : ℕ} (hk : c ^ 2 ^ k = 1) : c = 1 := by
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  have hZ : IsPGroup 2 (Subgroup.zpowers c) :=
    IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hm])
  have h := Quasithin.SzQ.eq_bot_of_isPGroup_two_of_le_fitting h2 hZ (Subgroup.zpowers_le.mpr hc)
  rwa [Subgroup.zpowers_eq_bot] at h

end CFSG.CGT.PushingUpLit.ThmOne

namespace CFSG.Quasithin.Vol2.Ch10.SecB.KRP
open CFSG.Open
variable {Q : Type} [Group Q]

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal.pCoreOf_subtype_map {B K : Subgroup Q} (hBK : B ≤ K) :
    (pCoreOf 2 (B.subgroupOf K)).map K.subtype = pCoreOf 2 B := by
  unfold pCoreOf
  rw [Subgroup.map_map]
  have h : K.subtype.comp (B.subgroupOf K).subtype =
      B.subtype.comp (Subgroup.subgroupOfEquivOfLe hBK).toMonoidHom := by
    ext x
    rfl
  rw [h, ← Subgroup.map_map, CFSG.pCore_map_iso 2 (Subgroup.subgroupOfEquivOfLe hBK)]

end CFSG.Quasithin.Vol2.Ch10.SecB.KRP

namespace CFSG.ASVolI
open CFSG.Open
variable {G : Type} [Group G]

public theorem burnsideI25b_pCoreOf_conj_mem (p : ℕ) {P : Subgroup G} {x r : G} (hx : x ∈ P)
    (hr : r ∈ pCoreOf p P) : x * r * x⁻¹ ∈ pCoreOf p P := by
  obtain ⟨r₀, hr₀, rfl⟩ := Subgroup.mem_map.1 hr
  refine Subgroup.mem_map.2 ⟨⟨x, hx⟩ * r₀ * ⟨x, hx⟩⁻¹, ?_, by simp⟩
  exact (CFSG.pCore_normal (p := p) (G := P)).conj_mem r₀ hr₀ ⟨x, hx⟩

end CFSG.ASVolI

namespace CFSG.Quasithin.C22Pf
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mk_eq_one_iff {H : Subgroup G} (h : ↥H) :
    QuotientGroup.mk' (CFSG.pCore 2 ↥H) h = 1 ↔ (h : G) ∈ pCoreOf 2 H := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · intro hy
    exact ⟨h, hy, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    have : z = h := Subtype.ext hzy
    rwa [this] at hz

end CFSG.Quasithin.C22Pf

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck155
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_section_of_le {X J : Subgroup G} (hXJ : X ≤ J) (Ker : Subgroup ↥X) [Ker.Normal]
    (hKer : (X ⊓ CFSG.Open.pCoreOf 2 J).subgroupOf X ≤ Ker) :
    ∃ (H : Subgroup (↥J ⧸ CFSG.pCore 2 ↥J)) (N : Subgroup H) (_ : N.Normal),
      Nonempty (↥X ⧸ Ker ≃* ↥H ⧸ N) := by
  set φ : ↥X →* ↥J ⧸ CFSG.pCore 2 ↥J :=
    (QuotientGroup.mk' (CFSG.pCore 2 ↥J)).comp (Subgroup.inclusion hXJ) with hφ
  set ψ : ↥X →* ↥φ.range := φ.rangeRestrict with hψ
  have hsurj : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hker : ψ.ker ≤ Ker := by
    intro x hx
    have h1 : φ x = 1 := by
      have := (MonoidHom.mem_ker.mp hx)
      exact congrArg Subtype.val this
    have h2 : Subgroup.inclusion hXJ x ∈ CFSG.pCore 2 ↥J := by
      rw [hφ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      exact h1
    have h3 : ((Subgroup.inclusion hXJ x : ↥J) : G) ∈ CFSG.Open.pCoreOf 2 J :=
      (Sec17.PropU.pu_mem_pCoreOf_iff _).mpr h2
    apply hKer
    rw [Subgroup.mem_subgroupOf]
    exact ⟨x.2, h3⟩
  have hNorm : (Ker.map ψ).Normal := Subgroup.Normal.map inferInstance ψ hsurj
  refine ⟨φ.range, Ker.map ψ, hNorm, ⟨?_⟩⟩
  set χ : ↥X →* ↥φ.range ⧸ Ker.map ψ := (QuotientGroup.mk' (Ker.map ψ)).comp ψ with hχ
  have hχs : Function.Surjective χ :=
    (QuotientGroup.mk'_surjective (Ker.map ψ)).comp hsurj
  have hχk : χ.ker = Ker := by
    ext x
    rw [MonoidHom.mem_ker, hχ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      have : x ∈ Subgroup.comap ψ (Ker.map ψ) := hx
      rw [Subgroup.comap_map_eq] at this
      exact (sup_le le_rfl hker) this
    · intro hx
      exact Subgroup.mem_map_of_mem _ hx
  exact (QuotientGroup.quotientMulEquivOfEq hχk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective χ hχs)

end CFSG.RankThree.PartTwo.Sec15.Liebeck155

namespace CFSG.CGT.PushingUpLit.ThmOne
open CFSG
open scoped commutatorElement
variable {L : Type*} [Group L] [Finite L]

public theorem odd_card_fittingSubgroup_of_pCore_two_eq_bot (h2 : pCore 2 L = ⊥) :
    Odd (Nat.card (fittingSubgroup L)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := fittingSubgroup L) 2 hdvd
  have hx2 : (x : L) ^ 2 ^ 1 = 1 := by
    rw [pow_one, ← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]
  have hx1 : (x : L) = 1 := eq_one_of_mem_fittingSubgroup_of_pow h2 x.2 hx2
  have : x = 1 := Subtype.ext hx1
  rw [this, orderOf_one] at hx
  exact absurd hx (by norm_num)

end CFSG.CGT.PushingUpLit.ThmOne

namespace CFSG.LocalAnalysis.GLTheoremA.TD4Le

public theorem isPGroup_pCoreOf (p : ℕ) {G : Type*} [Group G] (P : Subgroup G) :
    IsPGroup p ↥(CFSG.Open.pCoreOf p P) :=
  (CFSG.pCore_isPGroup (p := p) (G := ↥P)).map P.subtype

end CFSG.LocalAnalysis.GLTheoremA.TD4Le

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.L29GW

public theorem pPrimeCore_normal_eq_bot {D : Type} [Group D] [Finite D]
    (hO : pPrimeCore 2 D = ⊥) (M : Subgroup D) [M.Normal] : pPrimeCore 2 ↥M = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC : ((pPrimeCore 2 ↥M).map M.subtype).Normal := inferInstance
  have hcop : Nat.Coprime 2 (Nat.card ((pPrimeCore 2 ↥M).map M.subtype)) := by
    rw [Subgroup.card_map_of_injective M.subtype_injective]
    exact pPrimeCore_coprime_card
  have hle : (pPrimeCore 2 ↥M).map M.subtype ≤ pPrimeCore 2 D := le_sSup ⟨hC, hcop⟩
  rw [hO, le_bot_iff, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at hle
  exact le_bot_iff.mp hle

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.L29GW
