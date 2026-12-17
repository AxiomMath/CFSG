module

public import Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.GroupTheory.Sylow_4

public section

open Subgroup

namespace CFSG.ABGLocalTools

variable {G : Type*} [Group G]

@[expose] def IsSylowOf (p : ℕ) (P K : Subgroup G) : Prop :=
  ∃ Q : Sylow p K, (Q : Subgroup K).map K.subtype = P

namespace IsSylowOf

variable {p : ℕ} {P K N : Subgroup G}

theorem le (h : IsSylowOf p P K) : P ≤ K := by
  obtain ⟨Q, rfl⟩ := h
  exact Subgroup.map_subtype_le _

theorem isPGroup (h : IsSylowOf p P K) : IsPGroup p P := by
  obtain ⟨Q, rfl⟩ := h
  exact Q.isPGroup.map K.subtype

theorem exists_sylow_eq_subgroupOf (h : IsSylowOf p P K) :
    ∃ Q : Sylow p K, (Q : Subgroup K) = P.subgroupOf K := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Q, ?_⟩
  rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective]

end IsSylowOf

variable {p : ℕ}

theorem isSylowOf_iff [Finite G] [Fact p.Prime] {P K : Subgroup G} :
    IsSylowOf p P K ↔ P ≤ K ∧ IsPGroup p P ∧ ¬ p ∣ P.relIndex K := by
  constructor
  · intro h
    refine ⟨h.le, h.isPGroup, ?_⟩
    obtain ⟨Q, hQ⟩ := h.exists_sylow_eq_subgroupOf
    have := Q.not_dvd_index
    rwa [hQ] at this
  · rintro ⟨hle, hP, hdvd⟩
    have hP' : IsPGroup p (P.subgroupOf K) := hP.comap_subtype
    have hdvd' : ¬ p ∣ (P.subgroupOf K).index := hdvd
    refine ⟨hP'.toSylow hdvd', ?_⟩
    rw [IsPGroup.toSylow_coe, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hle]

theorem exists_isSylowOf [Finite G] (p : ℕ) [Fact p.Prime] (K : Subgroup G) :
    ∃ P : Subgroup G, IsSylowOf p P K := by
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow p K))
  exact ⟨_, Q, rfl⟩

theorem IsSylowOf.card_eq [Finite G] [Fact p.Prime] {P K : Subgroup G} (h : IsSylowOf p P K) :
    Nat.card P = p ^ (Nat.card K).factorization p := by
  obtain ⟨Q, rfl⟩ := h
  rw [Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity]

theorem isSylowOf_of_card [Finite G] [Fact p.Prime] {P K : Subgroup G} (hle : P ≤ K)
    (hcard : Nat.card P = p ^ (Nat.card K).factorization p) : IsSylowOf p P K := by
  have hcard' : Nat.card (P.subgroupOf K) = p ^ (Nat.card K).factorization p := by
    rw [← hcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  refine ⟨Sylow.ofCard (P.subgroupOf K) hcard', ?_⟩
  rw [Sylow.coe_ofCard, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hle]

theorem IsSylowOf.eq_of_le [Finite G] [Fact p.Prime] {P Q K : Subgroup G} (h : IsSylowOf p P K)
    (hPQ : P ≤ Q) (hQK : Q ≤ K) (hQ : IsPGroup p Q) : Q = P := by
  obtain ⟨S, hS⟩ := h.exists_sylow_eq_subgroupOf
  have hQ' : IsPGroup p (Q.subgroupOf K) := hQ.comap_subtype
  have hle : (S : Subgroup K) ≤ Q.subgroupOf K := by
    rw [hS]
    exact fun x hx => hPQ hx
  have heq : Q.subgroupOf K = (S : Subgroup K) := S.maximal_isPGroup.eq_of_ge hQ' hle
  apply le_antisymm _ hPQ
  intro x hx
  have hx' : (⟨x, hQK hx⟩ : K) ∈ Q.subgroupOf K := hx
  rw [heq, hS] at hx'
  exact hx'

theorem IsSylowOf.inf_of_le_normalizer [Finite G] [Fact p.Prime] {P K N : Subgroup G}
    (h : IsSylowOf p P K) (hNK : N ≤ K) (hKN : K ≤ normalizer (N : Set G)) :
    IsSylowOf p (P ⊓ N) N := by
  rw [isSylowOf_iff] at h ⊢
  obtain ⟨_, hP, hdvd⟩ := h
  refine ⟨inf_le_right, hP.to_inf_left, ?_⟩
  rw [Subgroup.inf_relIndex_right]
  have : (N.subgroupOf K).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNK).mpr hKN
  rw [← Subgroup.relIndex_subgroupOf hNK,
    ← relIndex_sup_eq_relIndex_of_normal (N.subgroupOf K) (P.subgroupOf K)]
  intro hdvd'
  exact hdvd (hdvd'.trans (Subgroup.relIndex_dvd_index_of_le le_sup_right))

theorem IsSylowOf.of_le [Finite G] [Fact p.Prime] {P K L : Subgroup G} (h : IsSylowOf p P K)
    (hPL : P ≤ L) (hLK : L ≤ K) : IsSylowOf p P L := by
  rw [isSylowOf_iff] at h ⊢
  obtain ⟨_, hP, hdvd⟩ := h
  refine ⟨hPL, hP, fun hdvd' => hdvd ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex P L K hPL hLK]
  exact hdvd'.mul_right _

theorem isSylowOf_map_subtype_iff [Finite G] [Fact p.Prime] (K : Subgroup G) {A B : Subgroup K} :
    IsSylowOf p (A.map K.subtype) (B.map K.subtype) ↔ IsSylowOf p A B := by
  rw [isSylowOf_iff, isSylowOf_iff, Subgroup.map_le_map_iff_of_injective K.subtype_injective,
    Subgroup.relIndex_map_map, Subgroup.ker_subtype, sup_bot_eq, sup_bot_eq]
  constructor
  · rintro ⟨hle, hA, hdvd⟩
    exact ⟨hle, hA.of_equiv (Subgroup.equivMapOfInjective A K.subtype K.subtype_injective).symm,
      hdvd⟩
  · rintro ⟨hle, hA, hdvd⟩
    exact ⟨hle, hA.map K.subtype, hdvd⟩

end CFSG.ABGLocalTools

end

namespace CFSG.LocalAnalysis.RankThreeUC.Section5.NotIsPrimePowTwoPowSubOne
variable {G : Type} [Group G] [Finite G]

public theorem exists_sylow_coe {T : Subgroup G} (hT : CFSG.ABGLocalTools.IsSylowOf 2 T ⊤) :
    ∃ S : Sylow 2 G, (S : Subgroup G) = T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, h2, hidx⟩ := CFSG.ABGLocalTools.isSylowOf_iff.1 hT
  rw [Subgroup.relIndex_top_right] at hidx
  exact ⟨h2.toSylow hidx, IsPGroup.toSylow_coe h2 hidx⟩

end CFSG.LocalAnalysis.RankThreeUC.Section5.NotIsPrimePowTwoPowSubOne

namespace CFSG.CGT.PushingUpLit.C2L
open CFSG
open CFSG.ABGLocalTools
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Local.P27.exists_isSylowOf_ge_of_le' {N T : Subgroup G} (hTN : T ≤ N) (hT : IsPGroup 2 T) :
    ∃ S : Subgroup G, IsSylowOf 2 S N ∧ T ≤ S := by
  obtain ⟨Q, hQ⟩ := (hT.comap_subtype (K := N)).exists_le_sylow
  refine ⟨(Q : Subgroup N).map N.subtype, ⟨Q, rfl⟩, fun x hx => ⟨⟨x, hTN hx⟩, hQ hx, rfl⟩⟩

end CFSG.CGT.PushingUpLit.C2L

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {K : Type} [Group K] [Finite K]

public theorem _root_.CFSG.Quasithin.H13.L32A.exists_conj_of_isSylowOf_726 {p : ℕ} [Fact p.Prime] {P P' J : Subgroup K}
    (h : IsSylowOf p P J) (h' : IsSylowOf p P' J) :
    ∃ k ∈ J, ∀ x : K, x ∈ P' ↔ k⁻¹ * x * k ∈ P := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq J Q Q'
  have key : ∀ y : J, y ∈ (Q' : Subgroup J) ↔ g⁻¹ * y * g ∈ (Q : Subgroup J) := by
    intro y
    rw [← hg]
    change y ∈ MulAut.conj g • (Q : Subgroup J) ↔ _
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  refine ⟨g, g.2, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * y * g, (key y).mp hy, by simp⟩
  · rintro ⟨z, hz, hzx⟩
    have hzx' : (z : K) = (g : K)⁻¹ * x * g := hzx
    have hx : x = (g : K) * z * (g : K)⁻¹ := by rw [hzx']; group
    have hxK : x ∈ J := by
      rw [hx]
      exact J.mul_mem (J.mul_mem g.2 z.2) (J.inv_mem g.2)
    refine ⟨⟨x, hxK⟩, (key _).mpr ?_, rfl⟩
    have : g⁻¹ * ⟨x, hxK⟩ * g = z := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hzx'.symm)
    rw [this]
    exact hz

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen

namespace CFSG.RankThree.GF2n.Parrott
open CFSG
open CFSG.ABGLocalTools
open Subgroup
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem _root_.CFSG.RankThree.GF2n.Parrott.exists_isSylowOf_ge'' {p : ℕ} {L P : Subgroup K} (hPL : P ≤ L)
    (hP : IsPGroup p P) : ∃ R : Subgroup K, IsSylowOf p R L ∧ P ≤ R := by
  obtain ⟨Q, hQ⟩ := (hP.comap_subtype (K := L)).exists_le_sylow
  exact ⟨(Q : Subgroup L).map L.subtype, ⟨Q, rfl⟩, fun x hx => ⟨⟨x, hPL hx⟩, hQ hx, rfl⟩⟩

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf)

public theorem isSylowOf_top_of_sylow_three {X : Type} [Group X] [Finite X] (S : Sylow 3 X) :
    IsSylowOf 3 (S : Subgroup X) ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [CFSG.ABGLocalTools.isSylowOf_iff, Subgroup.relIndex_top_right]
  exact ⟨le_top, S.isPGroup, S.not_dvd_index⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.RankThree.PartTwo.Sec13
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_zpowers_of_pow_three {c : G} (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) :
    Nat.card (Subgroup.zpowers c) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_zpowers, orderOf_eq_prime hc3 hc1]

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.EvenSmallLie.UnitarySix.Child5
open Subgroup
open CFSG.ABGLocalTools

public theorem _root_.CFSG.RankThree.PartTwo.Sec18.Item185Proof.le_of_isSylowOf_sub {G : Type} [Group G] {p : ℕ} {P K : Subgroup G} (h : IsSylowOf p P K) :
    P ≤ K := by
  obtain ⟨Q, rfl⟩ := h
  exact map_subtype_le _

end CFSG.EvenSmallLie.UnitarySix.Child5

namespace CFSG.RankThree.PartTwo.Sec11
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Late.exists_sylow_three_ge {P K : Subgroup G} (hP : IsPGroup 3 P) (hPK : P ≤ K) :
    ∃ S : Subgroup G, CFSG.ABGLocalTools.IsSylowOf 3 S K ∧ P ≤ S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ⟩ := (hP.comap_subtype (K := K)).exists_le_sylow
  exact ⟨(Q : Subgroup K).map K.subtype, ⟨Q, rfl⟩,
    fun x hx => ⟨⟨x, hPK hx⟩, hQ (Subgroup.mem_subgroupOf.mpr hx), rfl⟩⟩

end CFSG.RankThree.PartTwo.Sec11

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.ABGTheoremB.V56.exists_isSylowOf_ge_v6 {p : ℕ} {Q K : Subgroup G} (hQK : Q ≤ K)
    (hQ : IsPGroup p Q) : ∃ P : Subgroup G, IsSylowOf p P K ∧ Q ≤ P := by
  obtain ⟨S, hS⟩ := (hQ.comap_subtype (K := K) : IsPGroup p (Q.subgroupOf K)).exists_le_sylow
  refine ⟨(S : Subgroup K).map K.subtype, ⟨S, rfl⟩, ?_⟩
  intro q hq
  exact ⟨⟨q, hQK hq⟩, hS (show (⟨q, hQK hq⟩ : K) ∈ Q.subgroupOf K from hq), rfl⟩

end CFSG.ABGTheoremB

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21bTransProof
open scoped Pointwise

public theorem sylow_conj_exists {P : Type} [Group P] [Finite P] {U U₀ : Subgroup P}
    (hU : CFSG.ABGLocalTools.IsSylowOf 2 U ⊤) (hU₀ : CFSG.ABGLocalTools.IsSylowOf 2 U₀ ⊤) :
    ∃ g : P, Subgroup.map (MulAut.conj g).toMonoidHom U = U₀ := by
  obtain ⟨-, hUp, hUd⟩ := (CFSG.ABGLocalTools.isSylowOf_iff).mp hU
  obtain ⟨-, hUp₀, hUd₀⟩ := (CFSG.ABGLocalTools.isSylowOf_iff).mp hU₀
  rw [Subgroup.relIndex_top_right] at hUd
  rw [Subgroup.relIndex_top_right] at hUd₀
  have : Finite (Sylow 2 P) :=
    Finite.of_injective (fun Q : Sylow 2 P => (Q : Set P)) SetLike.coe_injective
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P (hUp.toSylow hUd) (hUp₀.toSylow hUd₀)
  refine ⟨g, ?_⟩
  have h1 : MulAut.conj g • U = U₀ := by
    have h2 : ((g • hUp.toSylow hUd : Sylow 2 P) : Subgroup P) =
        ((hUp₀.toSylow hUd₀ : Sylow 2 P) : Subgroup P) := by
      rw [hg]
    exact h2
  rw [← h1, Subgroup.pointwise_smul_def]
  rfl

end CFSG.LocalAnalysis.RankThreeUC.S15.K21bTransProof

namespace CFSG.QuasithinUnique.Setup.Lift
open CFSG.ABGLocalTools

public theorem _root_.CFSG.Quasithin.H13.NQBlock.isSylowOf_map' {X Y : Type*} [Group X] [Group Y] [Finite X] {p : ℕ} [Fact p.Prime]
    {P K : Subgroup X} (h : IsSylowOf p P K) (f : X →* Y) :
    IsSylowOf p (P.map f) (K.map f) := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Q.mapSurjective (f.subgroupMap_surjective K), ?_⟩
  rw [Sylow.coe_mapSurjective, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.QuasithinUnique.Setup.Lift

namespace CFSG.RankThree.PartTwo.Sec21.Item2110Res3Proof
open CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem exists_invariant_sylowOf {p : ℕ} [Fact p.Prime] {J E : Subgroup G}
    (hEN : E ≤ normalizer (J : Set G)) (hEp : IsPGroup p E) :
    ∃ P : Subgroup G, CFSG.ABGLocalTools.IsSylowOf p P J ∧ E ≤ normalizer (P : Set G) := by
  classical
  set W : Subgroup G := J ⊔ E with hW
  have hJW : J ≤ W := le_sup_left
  have hEW : E ≤ W := le_sup_right
  have hWN : W ≤ normalizer (J : Set G) := sup_le le_normalizer hEN
  have hE' : IsPGroup p (E.subgroupOf W) := hEp.comap_subtype
  obtain ⟨Q, hQ⟩ := hE'.exists_le_sylow
  set S : Subgroup G := (Q : Subgroup W).map W.subtype with hS
  have hSW : CFSG.ABGLocalTools.IsSylowOf p S W := ⟨Q, rfl⟩
  have hES : E ≤ S := by
    intro e he
    exact ⟨⟨e, hEW he⟩, hQ (Subgroup.mem_subgroupOf.mpr he), rfl⟩
  refine ⟨S ⊓ J, hSW.inf_of_le_normalizer hJW hWN, ?_⟩
  intro e he
  rw [mem_normalizer_iff]
  intro x
  have h1 := (mem_normalizer_iff.mp (le_normalizer (hES he)) x)
  have h2 := (mem_normalizer_iff.mp (hEN he) x)
  constructor
  · rintro ⟨hxS, hxJ⟩
    exact ⟨h1.mp hxS, h2.mp hxJ⟩
  · rintro ⟨hxS, hxJ⟩
    exact ⟨h1.mpr hxS, h2.mpr hxJ⟩

end CFSG.RankThree.PartTwo.Sec21.Item2110Res3Proof

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sylowOf_ge {p : ℕ} [Fact p.Prime] {K Q : Subgroup G} (hQK : Q ≤ K)
    (hQ : IsPGroup p Q) : ∃ P : Subgroup G, CFSG.ABGLocalTools.IsSylowOf p P K ∧ Q ≤ P := by
  obtain ⟨S, hS⟩ := (hQ.comap_subtype (K := K)).exists_le_sylow
  exact ⟨(S : Subgroup K).map K.subtype, ⟨S, rfl⟩,
    fun x hx => ⟨⟨x, hQK hx⟩, hS hx, rfl⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21dA8Proof
variable {S : Type} {S' : Type} [Group S] [Group S']

public theorem _root_.CFSG.RankThree.PartTwo.Late.kfParO8_sylow_map [Finite S] [Finite S'] (φ : S ≃* S') {U : Subgroup S}
    (h : CFSG.ABGLocalTools.IsSylowOf 2 U ⊤) :
    CFSG.ABGLocalTools.IsSylowOf 2 (U.map φ.toMonoidHom) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [CFSG.ABGLocalTools.isSylowOf_iff] at h ⊢
  obtain ⟨-, hp, hdvd⟩ := h
  refine ⟨le_top, hp.of_equiv (U.equivMapOfInjective φ.toMonoidHom φ.injective), ?_⟩
  rw [Subgroup.relIndex_top_right, Subgroup.index_map_of_bijective φ.bijective]
  rwa [Subgroup.relIndex_top_right] at hdvd

end CFSG.LocalAnalysis.RankThreeUC.S15.K21dA8Proof

namespace CFSG.RankThree.PartTwo.Sec12
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.SteinbergBS.isSylowOf_exists_map_conj [Finite G] {p : ℕ} [Fact p.Prime] {P P' D : Subgroup G}
    (hP : IsSylowOf p P D) (hP' : IsSylowOf p P' D) :
    ∃ x ∈ D, P' = P.map (MulAut.conj x).toMonoidHom := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨Q', rfl⟩ := hP'
  obtain ⟨d, hd⟩ := MulAction.exists_smul_eq D Q Q'
  refine ⟨d, d.2, ?_⟩
  rw [← hd, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end CFSG.RankThree.PartTwo.Sec12

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.autData_conjNormal_aux_isSylowOf_map {G G' : Type*} [Group G] [Group G'] [Finite G] {p : ℕ} [Fact p.Prime]
    (φ : G →* G') {P K : Subgroup G} (h : IsSylowOf p P K) :
    IsSylowOf p (P.map φ) (K.map φ) := by
  obtain ⟨Q, rfl⟩ := h
  let ψ : K →* K.map φ :=
    (φ.comp K.subtype).codRestrict (K.map φ) (fun x => ⟨x, x.2, rfl⟩)
  have hψ : Function.Surjective ψ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨Q.mapSurjective hψ, ?_⟩
  rw [Sylow.coe_mapSurjective, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.ComponentClassification.HarrisLit

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_of_normalized_of_not_dvd_index {p : ℕ} [Fact p.Prime] {K Z Q : Subgroup G}
    (hZK : Z ≤ K) (hKZ : K ≤ normalizer (Z : Set G)) (hZ : IsPGroup p Z) (hQ : IsPGroup p Q)
    (hQK : ¬ p ∣ (Q.subgroupOf K).index) : Z ≤ Q := by
  have : (Z.comap K.subtype).Normal := (normal_subgroupOf_iff_le_normalizer hZK).mpr hKZ
  let S : Sylow p K := (hQ.comap_subtype (K := K)).toSylow hQK
  have h := (hZ.comap_subtype (K := K)).le_sylow_of_normal S
  intro z hz
  exact h (show (⟨z, hZK hz⟩ : K) ∈ Z.subgroupOf K from hz)

end CFSG

namespace CFSG.CGT.PushingUpLit.LIT.Foote.L54
open CFSG
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Bk.exists_isSylowOf_ge_two {A K : Subgroup G} (hA : IsPGroup 2 A) (hAK : A ≤ K) :
    ∃ S : Subgroup G, IsSylowOf 2 S K ∧ A ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA' : IsPGroup 2 (A.subgroupOf K) := hA.comap_subtype
  obtain ⟨Q, hQ⟩ := hA'.exists_le_sylow
  refine ⟨(Q : Subgroup K).map K.subtype, ⟨Q, rfl⟩, fun x hx => ?_⟩
  have hx' : (⟨x, hAK hx⟩ : ↥K) ∈ A.subgroupOf K := hx
  exact ⟨⟨x, hAK hx⟩, hQ hx', rfl⟩

end CFSG.CGT.PushingUpLit.LIT.Foote.L54

namespace CFSG.CGT.PushingUpLit.C2L.Tame
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.CGT.PushingUpLit.C2L.inf_lt_left_of_ne {P Q : Subgroup G} (hP : IsSylowOf 2 P ⊤) (hQ : IsSylowOf 2 Q ⊤)
    (hne : P ≠ Q) : P ⊓ Q < P := by
  refine lt_of_le_of_ne inf_le_left fun h => hne ?_
  have hPQ : P ≤ Q := by rw [← h]; exact inf_le_right
  exact (hP.eq_of_le hPQ le_top hQ.isPGroup).symm

end CFSG.CGT.PushingUpLit.C2L.Tame

namespace CFSG.LocalAnalysis.UniquenessCase.UC6
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.zje_exists_isSylowOf_ge {p : ℕ} [Fact p.Prime] {K Q : Subgroup G} (hQK : Q ≤ K)
    (hQ : IsPGroup p Q) : ∃ P : Subgroup G, IsSylowOf p P K ∧ Q ≤ P := by
  obtain ⟨S, hS⟩ := (hQ.comap_subtype (K := K)).exists_le_sylow
  refine ⟨(S : Subgroup K).map K.subtype, ⟨S, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hQK hx⟩, hS hx, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.ABGLocalTools

public theorem pgroup_le_sylow_of_normal {G : Type*} [Group G] [Finite G] {T M N : Subgroup G}
    (hT : IsSylowOf 2 T M) (hNM : N ≤ M) (hMN : M ≤ Subgroup.normalizer (N : Set G))
    (hN : IsPGroup 2 ↥N) : N ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsup := hT.isPGroup.to_sup_of_normal_right' hN (hT.le.trans hMN)
  have h := hT.eq_of_le le_sup_left (sup_le hT.le hNM) hsup
  exact (le_sup_right : N ≤ T ⊔ N).trans h.le

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.OddStandard.Solomon75
open Subgroup

public theorem exists_conj_mem_sylow_of_pow {G : Type} [Group G] [Finite G] (S : Sylow 2 G) {y : G}
    {j : ℕ} (hy : y ^ (2 ^ j) = 1) : ∃ g : G, g * y * g⁻¹ ∈ (S : Subgroup G) := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 ↥(zpowers y) := by
    have h2 : orderOf y ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one hy
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
    exact IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hm])
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q S
  refine ⟨g, ?_⟩
  have hyQ : y ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers y)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨y, hyQ, by simp [MulAut.conj_apply]⟩

end CFSG.OddStandard.Solomon75

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.ABGLocalTools
open Subgroup
variable {G : Type} [Group G]

public theorem sr630e_exists_isSylowOf_le [Finite G] {p : ℕ} [Fact p.Prime] {B H : Subgroup G}
    (hBH : B ≤ H) (hB : IsPGroup p B) : ∃ W : Subgroup G, IsSylowOf p W H ∧ B ≤ W := by
  have hB' : IsPGroup p (B.subgroupOf H) := hB.comap_subtype
  obtain ⟨S, hS⟩ := hB'.exists_le_sylow
  refine ⟨(S : Subgroup H).map H.subtype, ⟨S, rfl⟩, fun b hb => ?_⟩
  exact ⟨⟨b, hBH hb⟩, hS (show (⟨b, hBH hb⟩ : H) ∈ B.subgroupOf H from hb), rfl⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.L34CIT
open Subgroup
open scoped Pointwise
variable {A : Type} [Group A]

public theorem _root_.CFSG.conj_smul_eq_map' (a : A) (H : Subgroup A) :
    MulAut.conj a • H = H.map (MulAut.conj a).toMonoidHom :=
  rfl

end CFSG.Quasithin.L34CIT

namespace CFSG.RankThree.PartTwo.Sec13.F135Last

public theorem exists_sylowOf_ge {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P Y : Subgroup G} (hP : IsPGroup p P) (hPY : P ≤ Y) :
    ∃ S : Subgroup G, CFSG.ABGLocalTools.IsSylowOf p S Y ∧ P ≤ S := by
  obtain ⟨S, hS⟩ := IsPGroup.exists_le_sylow (hP.comap_subtype (K := Y))
  refine ⟨(S : Subgroup Y).map Y.subtype, ⟨S, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hPY hx⟩, hS hx, rfl⟩

end CFSG.RankThree.PartTwo.Sec13.F135Last

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.CGT.PushingUpLit.SolKNA.le_sylow_of_le_normalizer_aux {P K A : Subgroup G} (hP : IsSylowOf 2 P K) (hAK : A ≤ K)
    (hKA : K ≤ Subgroup.normalizer (A : Set G)) (hA : IsPGroup 2 A) : A ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := hP.exists_sylow_eq_subgroupOf
  have : (Subgroup.comap K.subtype A).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAK).mpr hKA
  have hle : A.subgroupOf K ≤ (Q : Subgroup K) := (hA.comap_subtype (K := K)).le_sylow_of_normal Q
  rw [hQ] at hle
  intro x hx
  exact hle (show (⟨x, hAK hx⟩ : K) ∈ A.subgroupOf K from hx)

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
variable {H : Type*} [Group H]

public theorem lif_isSylowOf_map [Finite H] {p : ℕ} [Fact p.Prime] {N : Subgroup H} [N.Normal]
    {A B : Subgroup H} (h : IsSylowOf p A B) :
    IsSylowOf p (A.map (QuotientGroup.mk' N)) (B.map (QuotientGroup.mk' N)) := by
  rw [isSylowOf_iff] at h ⊢
  obtain ⟨hAB, hA, hdvd⟩ := h
  refine ⟨Subgroup.map_mono hAB, hA.map _, fun hdvd' => hdvd ?_⟩
  rw [← Subgroup.relIndex_comap, QuotientGroup.comap_map_mk'] at hdvd'
  exact hdvd'.trans (Subgroup.relIndex_dvd_of_le_left _ le_sup_right)

end CFSG.ABGTheoremB

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k335exs_isSylowOf_top {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : CFSG.ABGLocalTools.IsSylowOf p (P : Subgroup G) ⊤ := by
  have h1 : IsPGroup p ((P : Subgroup G).subgroupOf ⊤) := P.isPGroup.comap_subtype
  have h2 : ¬ p ∣ ((P : Subgroup G).subgroupOf ⊤).index := by
    intro hd
    have h3 := (Subgroup.relIndex_dvd_index_of_le (le_top : (P : Subgroup G) ≤ ⊤))
    exact P.not_dvd_index (dvd_trans (show p ∣ (P : Subgroup G).relIndex ⊤ from hd) h3)
  refine ⟨h1.toSylow h2, ?_⟩
  simp

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

namespace CFSG.GroupTheory
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

public theorem exists_isSylowOf_normalized_ctl {K Q : Subgroup G} (hQ : IsPGroup p Q)
    (hQK : Q ≤ normalizer (K : Set G)) :
    ∃ P : Subgroup G, IsSylowOf p P K ∧ Q ≤ normalizer (P : Set G) := by
  classical
  let : MulAction Q (Sylow p K) := MulAction.compHom (Sylow p K) (Subgroup.inclusion hQK)
  have : Finite (Sylow p K) := Sylow.finite_of_finiteIndex (Classical.choice (Sylow.nonempty))
  obtain ⟨P₀, hP₀fix⟩ :=
    hQ.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p K)
      (not_dvd_card_sylow (p := p) (G := K))
  refine ⟨(P₀ : Subgroup K).map K.subtype, ⟨P₀, rfl⟩, ?_⟩
  have hforward : ∀ q : Q, ∀ x ∈ (P₀ : Subgroup K).map K.subtype,
      (q : G) * x * (q : G)⁻¹ ∈ (P₀ : Subgroup K).map K.subtype := by
    intro q x hx
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hx
    have hfix : (Subgroup.inclusion hQK q) • P₀ = P₀ := by
      simpa only [MulAction.compHom_smul_def] using MulAction.mem_fixedPoints.mp hP₀fix q
    have hsm : (Subgroup.inclusion hQK q) • (P₀ : Subgroup K) = (P₀ : Subgroup K) := by
      rw [← Sylow.pointwise_smul_def, hfix]
    have hmem : (Subgroup.inclusion hQK q) • k ∈ (P₀ : Subgroup K) := by
      have h := Subgroup.smul_mem_pointwise_smul k (Subgroup.inclusion hQK q) (P₀ : Subgroup K) hk
      rwa [hsm] at h
    have hmemG : (((Subgroup.inclusion hQK q) • k : K) : G) ∈ (P₀ : Subgroup K).map K.subtype :=
      Subgroup.mem_map_of_mem K.subtype hmem
    have hcoe : (((Subgroup.inclusion hQK q) • k : K) : G) = (q : G) * (k : G) * (q : G)⁻¹ := rfl
    rwa [hcoe] at hmemG
  intro q hq
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact hforward ⟨q, hq⟩ x
  · intro hx
    have h := hforward (⟨q, hq⟩ : Q)⁻¹ (q * x * q⁻¹) hx
    simpa [mul_assoc] using h

end CFSG.GroupTheory

namespace CFSG.CGT.Stroth77.Stroth43Sc
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.Parrott.lemma34_exists_isSylowOf_ge {Q K : Subgroup G} (hQK : Q ≤ K) (hQ : IsPGroup 2 Q) :
    ∃ P : Subgroup G, IsSylowOf 2 P K ∧ Q ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ' : IsPGroup 2 (Q.subgroupOf K) := hQ.comap_subtype
  obtain ⟨R, hR⟩ := hQ'.exists_le_sylow
  refine ⟨(R : Subgroup K).map K.subtype, ⟨R, rfl⟩, fun q hq => ?_⟩
  exact ⟨⟨q, hQK hq⟩, hR (Subgroup.mem_subgroupOf.mpr hq), rfl⟩

end CFSG.CGT.Stroth77.Stroth43Sc

namespace CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar
open CFSG.ABGLocalTools

public theorem _root_.CFSG.GH74.Generic.BProg.B2.twoSided_exists_isSylowOf_ge {G : Type*} [Group G] {p : ℕ} {K P : Subgroup G}
    (hPK : P ≤ K) (hP : IsPGroup p P) : ∃ T : Subgroup G, IsSylowOf p T K ∧ P ≤ T := by
  obtain ⟨Q, hQ⟩ := IsPGroup.exists_le_sylow (hP.comap_subtype (K := K))
  refine ⟨(Q : Subgroup K).map K.subtype, ⟨Q, rfl⟩, fun x hx => ?_⟩
  exact Subgroup.mem_map_of_mem K.subtype
    (hQ (show (⟨x, hPK hx⟩ : K) ∈ P.comap K.subtype from hx))

end CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22na_le_sylow_of_normal {P T X : Subgroup G} (hT : IsSylowOf 2 T P) (hXP : X ≤ P)
    (hPX : P ≤ Subgroup.normalizer (X : Set G)) (hX2 : IsPGroup 2 X) : X ≤ T := by
  obtain ⟨Q, hQ⟩ := hT
  have hn : (X.subgroupOf P).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hXP).mpr hPX
  have hp : IsPGroup 2 (X.subgroupOf P) := hX2.of_equiv (Subgroup.subgroupOfEquivOfLe hXP).symm
  have hle : X.subgroupOf P ≤ (Q : Subgroup ↥P) := hp.le_sylow_of_normal Q
  rw [← hQ, ← Subgroup.map_subgroupOf_eq_of_le hXP]
  exact Subgroup.map_mono hle

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.GH74.GLS
open Subgroup
open CFSG
open CFSG.ABGLocalTools
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.EvenBN.TrialityD4.exists_conj_le_of_isSylowOf_D4 {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {P K X : Subgroup G} (hP : IsSylowOf p P K) (hXK : X ≤ K) (hX : IsPGroup p X) :
    ∃ k ∈ K, ∀ y ∈ X, k⁻¹ * y * k ∈ P := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨Q', hQ'⟩ := (hX.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq K Q Q'
  refine ⟨c, c.2, fun y hy => ?_⟩
  have hy' : (⟨y, hXK hy⟩ : K) ∈ ((c • Q : Sylow p K) : Subgroup K) := hQ' hy
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy'
  exact ⟨_, hy', by simp [MulAut.inv_apply]⟩

end CFSG.GH74.GLS

namespace CFSG.ComponentClassification.RankTwoAlt.Seven
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G]

public theorem card_le_card_of_isSylowOf [Finite G] {p : ℕ} [Fact p.Prime] {S K Q : Subgroup G}
    (hS : IsSylowOf p S K) (hQK : Q ≤ K) (hQ : IsPGroup p Q) : Nat.card Q ≤ Nat.card S := by
  obtain ⟨S', hS'⟩ := (hQ.comap_subtype (K := K)).exists_le_sylow
  have h1 : Nat.card (Q.subgroupOf K) = Nat.card Q :=
    Nat.card_congr (subgroupOfEquivOfLe hQK).toEquiv
  have h2 : Nat.card (Q.subgroupOf K) ≤ Nat.card (S' : Subgroup K) := card_le_of_le hS'
  rw [hS.card_eq, ← Sylow.card_eq_multiplicity S', ← h1]
  exact h2

end CFSG.ComponentClassification.RankTwoAlt.Seven

namespace CFSG.ABGTheoremB.V56
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem exists_mem_conj_of_isSylowOf [Finite G] {p : ℕ} [Fact p.Prime]
    {P P' K : Subgroup G} (h : IsSylowOf p P K) (h' : IsSylowOf p P' K) :
    ∃ k ∈ K, ∀ x : G, x ∈ P' ↔ k⁻¹ * x * k ∈ P := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q Q'
  have key : ∀ y : K, y ∈ (Q' : Subgroup K) ↔ g⁻¹ * y * g ∈ (Q : Subgroup K) := by
    intro y
    rw [← hg]
    change y ∈ MulAut.conj g • (Q : Subgroup K) ↔ _
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  refine ⟨g, g.2, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * y * g, (key y).mp hy, by simp⟩
  · rintro ⟨z, hz, hzx⟩
    have hzx' : (z : G) = (g : G)⁻¹ * x * g := hzx
    have hx : x = (g : G) * z * (g : G)⁻¹ := by rw [hzx']; group
    have hxK : x ∈ K := by
      rw [hx]
      exact K.mul_mem (K.mul_mem g.2 z.2) (K.inv_mem g.2)
    refine ⟨⟨x, hxK⟩, (key _).mpr ?_, rfl⟩
    have : g⁻¹ * ⟨x, hxK⟩ * g = z := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hzx'.symm)
    rw [this]
    exact hz

end CFSG.ABGTheoremB.V56

namespace CFSG.RankThree.PartTwo.Sec10
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
open scoped Matrix
variable {G : Type*} [Group G]

public theorem _root_.CFSG.GH74.Generic.isSylowOf_map_conj_aux [Finite G] {p : ℕ} [Fact p.Prime] {P K : Subgroup G}
    (h : IsSylowOf p P K) (g : G) :
    IsSylowOf p (P.map (MulAut.conj g).toMonoidHom) (K.map (MulAut.conj g).toMonoidHom) :=
  CFSG.ABGLocalTools.isSylowOf_of_card (Subgroup.map_mono h.le) (by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective,
      Subgroup.card_map_of_injective (MulAut.conj g).injective, h.card_eq])

end CFSG.RankThree.PartTwo.Sec10

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.ABGLocalTools
open Subgroup

public theorem kSecLift_isSylowOf_map {X Y : Type*} [Group X] [Finite X] [Group Y] {p : ℕ} [Fact p.Prime]
    {P K : Subgroup X} (h : IsSylowOf p P K) (f : X →* Y) : IsSylowOf p (P.map f) (K.map f) := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Q.mapSurjective (f.subgroupMap_surjective K), ?_⟩
  rw [Sylow.coe_mapSurjective, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.OddStandard.ONan76
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.GH72.Sec3Setting.exists_conj_le_of_isSylowOf_poly {K P Q : Subgroup G} (hP : IsSylowOf 2 P K) (hQK : Q ≤ K)
    (hQ : IsPGroup 2 Q) : ∃ c ∈ K, ∀ q ∈ Q, c * q * c⁻¹ ∈ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P₀, hP₀⟩ := hP.exists_sylow_eq_subgroupOf
  have hQ' : IsPGroup 2 (Q.subgroupOf K) := hQ.comap_subtype
  obtain ⟨R, hR⟩ := hQ'.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq K R P₀
  refine ⟨c, c.2, fun q hq => ?_⟩
  have h1 : MulAut.conj c • (⟨q, hQK hq⟩ : K) ∈ MulAut.conj c • (R : Subgroup K) :=
    smul_mem_pointwise_smul _ (MulAut.conj c) (R : Subgroup K) (hR (mem_subgroupOf.mpr hq))
  rw [← Sylow.coe_subgroup_smul, hc, hP₀, mem_subgroupOf] at h1
  exact h1

end CFSG.OddStandard.ONan76

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.ElevenNine
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_conj_map_eq_of_isSylowOf {p : ℕ} [Fact p.Prime] {P Q H : Subgroup G}
    (hP : CFSG.ABGLocalTools.IsSylowOf p P H)
    (hQ : CFSG.ABGLocalTools.IsSylowOf p Q H) :
    ∃ g ∈ H, P.map (MulAut.conj g).toMonoidHom = Q := by
  obtain ⟨P', hP'⟩ := hP.exists_sylow_eq_subgroupOf
  obtain ⟨Q', hQ'⟩ := hQ.exists_sylow_eq_subgroupOf
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (↥H) P' Q'
  have hsub : (P' : Subgroup ↥H).map (MulAut.conj g).toMonoidHom = (Q' : Subgroup ↥H) := by
    have h := congrArg (fun S : Sylow p ↥H => (S : Subgroup ↥H)) hg
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
    convert h using 2
    ext x
    rfl
  have hleft : ((P' : Subgroup ↥H).map (MulAut.conj g).toMonoidHom).map H.subtype =
      P.map (MulAut.conj (g : G)).toMonoidHom := by
    rw [Subgroup.map_map]
    have hcomp : H.subtype.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj (g : G)).toMonoidHom.comp H.subtype := by
      ext x
      rfl
    rw [hcomp, ← Subgroup.map_map, hP', Subgroup.map_subgroupOf_eq_of_le hP.le]
  refine ⟨(g : G), g.2, ?_⟩
  calc P.map (MulAut.conj (g : G)).toMonoidHom
      = ((P' : Subgroup ↥H).map (MulAut.conj g).toMonoidHom).map H.subtype := hleft.symm
    _ = (Q' : Subgroup ↥H).map H.subtype := by rw [hsub]
    _ = Q := by rw [hQ', Subgroup.map_subgroupOf_eq_of_le hQ.le]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.ElevenNine

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C
open Subgroup
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {k : ℕ}

public theorem frattini_le_sup_normalizer {q : ℕ} [Fact q.Prime] {H K S : Subgroup G}
    (hKH : K ≤ H) (hHK : H ≤ normalizer (K : Set G))
    (hS : CFSG.ABGLocalTools.IsSylowOf q S K) :
    H ≤ K ⊔ (H ⊓ normalizer (S : Set G)) := by
  classical
  have : (K.subgroupOf H).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).2 hHK
  obtain ⟨hSK, hSp, _⟩ := CFSG.ABGLocalTools.isSylowOf_iff.1 hS
  have hSH : S ≤ H := hSK.trans hKH
  have hS' : CFSG.ABGLocalTools.IsSylowOf q (S.subgroupOf H) (K.subgroupOf H) := by
    refine CFSG.ABGLocalTools.isSylowOf_iff.2 ⟨fun x hx => hSK hx, hSp.comap_subtype, ?_⟩
    rwa [Subgroup.relIndex_subgroupOf hKH]
  obtain ⟨S₀, hS₀⟩ := hS'
  have hF : Subgroup.normalizer (((S₀ : Subgroup ↥(K.subgroupOf H)).map
      (K.subgroupOf H).subtype : Subgroup ↥H) : Set ↥H) ⊔ K.subgroupOf H = ⊤ :=
    Sylow.normalizer_sup_eq_top S₀
  rw [hS₀] at hF
  intro h hh
  have hmem : (⟨h, hh⟩ : ↥H) ∈ Subgroup.normalizer ((S.subgroupOf H : Subgroup ↥H) : Set ↥H) ⊔
      K.subgroupOf H := by
    rw [hF]
    trivial
  obtain ⟨n, hn, k, hk, hnk⟩ := Subgroup.mem_sup_of_normal_right.1 hmem
  have hnG : (n : G) ∈ normalizer (S : Set G) := by
    have hn' := hn
    rw [Subgroup.mem_normalizer_iff] at hn' ⊢
    intro x
    constructor
    · intro hx
      exact (hn' ⟨x, hSH hx⟩).1 hx
    · intro hx
      have hxH : x ∈ H := by
        have h1 : (n : G) * x * (n : G)⁻¹ ∈ H := hSH hx
        have := H.mul_mem (H.mul_mem (H.inv_mem n.2) h1) n.2
        simpa [mul_assoc] using this
      exact (hn' ⟨x, hxH⟩).2 hx
  have hh' : h = (n : G) * (k : G) := congrArg Subtype.val hnk.symm
  rw [hh']
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨n.2, hnG⟩) (Subgroup.mem_sup_left hk)

end CFSG.LocalAnalysis.RankThreeUC.AGL81C

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.w16q_relIndex_sup_eq_self_of_le_normalizer {T K : Subgroup G} (hTK : T ≤ normalizer (K : Set G)) :
    T.relIndex (T ⊔ K) = T.relIndex K := by
  have hKA : K ≤ T ⊔ K := le_sup_right
  have hN : (K.subgroupOf (T ⊔ K)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKA).mpr (sup_le hTK Subgroup.le_normalizer)
  have h1 := CFSG.ABGLocalTools.relIndex_sup_eq_relIndex_of_normal (K.subgroupOf (T ⊔ K))
    (T.subgroupOf (T ⊔ K))
  have h2 : K.subgroupOf (T ⊔ K) ⊔ T.subgroupOf (T ⊔ K) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hKA le_sup_left, sup_comm]
    exact Subgroup.subgroupOf_self _
  rw [h2, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hKA] at h1
  exact h1

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.GH74.GLS.Stage2.Local.P27
open Subgroup
open CFSG
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.Bg.Pu5.L295B.exists_conj_forall_mem [Finite G] {K T R : Subgroup G} (hT : IsSylowOf 2 T K) (hRK : R ≤ K)
    (hR : IsPGroup 2 ↥R) : ∃ k ∈ K, ∀ y ∈ R, k⁻¹ * y * k ∈ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hQ⟩ := hT.exists_sylow_eq_subgroupOf
  have hR' : IsPGroup 2 ↥(R.subgroupOf K) := hR.comap_subtype
  obtain ⟨Q', hQ'⟩ := hR'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ↥K Q Q'
  refine ⟨(g : G), g.2, fun y hy => ?_⟩
  have hyK : y ∈ K := hRK hy
  have h1 : (⟨y, hyK⟩ : ↥K) ∈ (Q' : Subgroup ↥K) := hQ' hy
  rw [← hg] at h1
  have h2 : g⁻¹ * (⟨y, hyK⟩ : ↥K) * g ∈ (Q : Subgroup ↥K) := by
    change (⟨y, hyK⟩ : ↥K) ∈ MulAut.conj g • (Q : Subgroup ↥K) at h1
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply] at h1
    exact h1
  rw [hQ] at h2
  exact h2

end CFSG.GH74.GLS.Stage2.Local.P27

namespace CFSG.CGT.PushingUpLit.LIT.Foote.L54
open CFSG
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Bk.isSylowOf_two_sup_of_odd {T D : Subgroup G} (hT : IsPGroup 2 T)
    (hTD : T ≤ Subgroup.normalizer (D : Set G)) (hD : Odd (Nat.card D)) :
    IsSylowOf 2 T (T ⊔ D) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isSylowOf_iff]
  refine ⟨le_sup_left, hT, ?_⟩
  set K := T ⊔ D with hK
  have hDK : D ≤ K := le_sup_right
  have hTK : T ≤ K := le_sup_left
  have hKN : K ≤ Subgroup.normalizer (D : Set G) := sup_le hTD Subgroup.le_normalizer
  have hnorm : (D.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hDK).mpr hKN
  have h1 := relIndex_sup_eq_relIndex_of_normal (D.subgroupOf K) (T.subgroupOf K)
  have htop : D.subgroupOf K ⊔ T.subgroupOf K = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hDK hTK, sup_comm, ← hK, Subgroup.subgroupOf_self]
  rw [htop, Subgroup.relIndex_top_right] at h1
  have h2 : (T.subgroupOf K).relIndex (D.subgroupOf K) ∣ Nat.card (D.subgroupOf K) :=
    Subgroup.relIndex_dvd_card _ _
  have h3 : Nat.card (D.subgroupOf K) = Nat.card D :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDK).toEquiv
  intro hdvd
  have hrel : T.relIndex K = (T.subgroupOf K).index := rfl
  rw [hrel, h1] at hdvd
  rw [h3] at h2
  exact (Nat.not_even_iff_odd.2 hD) (even_iff_two_dvd.2 (hdvd.trans h2))

end CFSG.CGT.PushingUpLit.LIT.Foote.L54

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem ystar_normal_aux7 {T : Subgroup X} (hT : CFSG.ABGLocalTools.IsSylowOf 2 T ⊤) (g : X) :
    CFSG.ABGLocalTools.IsSylowOf 2 (T.map (MulAut.conj g).toMonoidHom) ⊤ := by
  refine CFSG.ABGLocalTools.isSylowOf_of_card le_top ?_
  rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  exact hT.card_eq

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG
open scoped commutatorElement
universe u
variable {K : Type} [Group K] [Finite K] {p : ℕ}

public theorem zpowers_eq_of_mem_ne_one [Fact p.Prime] {A : Subgroup K} (hA : Nat.card A = p) {u : K}
    (hu : u ∈ A) (hu1 : u ≠ 1) : A = Subgroup.zpowers u := by
  have hup : u ^ p = 1 := by
    have := pow_card_eq_one' (G := A) (x := ⟨u, hu⟩)
    rw [hA] at this
    exact congrArg Subtype.val this
  have hord : orderOf u = p := orderOf_eq_prime hup hu1
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hu) (by
    rw [hA, Nat.card_zpowers, hord])).symm

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.ABGLocalTools
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius.pt_isSylowOf_of_le [Fact p.Prime] (Q : Sylow p G) {K : Subgroup G}
    (hQK : (Q : Subgroup G) ≤ K) : IsSylowOf p (Q : Subgroup G) K :=
  isSylowOf_iff.mpr ⟨hQK, Q.isPGroup, fun h =>
    Q.not_dvd_index (h.trans (relIndex_dvd_index_of_le hQK))⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.CGT.PushingUpLit.T2KR
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec3.Sims321.le_of_isSylowOf' {T K : Subgroup G} (h : CFSG.ABGLocalTools.IsSylowOf 2 T K) : T ≤ K := by
  obtain ⟨Q, rfl⟩ := h
  exact Subgroup.map_subtype_le _

end CFSG.CGT.PushingUpLit.T2KR

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup

public theorem le_of_isSylowOf_of_normalizer {Y : Type} [Group Y] [Finite Y] {p : ℕ} [Fact p.Prime]
    {P K T : Subgroup Y} (hP : CFSG.ABGLocalTools.IsSylowOf p P K)
    (hKP : K ≤ normalizer (P : Set Y)) (hTK : T ≤ K) (hT : IsPGroup p T) : T ≤ P := by
  obtain ⟨Q, hQ⟩ := hP.exists_sylow_eq_subgroupOf
  have hQn : (Q : Subgroup K).Normal := by
    rw [hQ]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hP.le).mpr hKP
  have hT' : IsPGroup p (T.subgroupOf K) := hT.comap_subtype
  obtain ⟨Q', hTQ'⟩ := hT'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q Q'
  have hQQ' : Q' = Q := by
    have := hQn
    rw [← hg]
    exact Sylow.smul_eq_of_normal
  intro x hx
  have h1 : (⟨x, hTK hx⟩ : K) ∈ T.subgroupOf K := hx
  have h2 := hTQ' h1
  rw [hQQ', hQ] at h2
  exact h2

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup
open CFSG.ABGLocalTools
variable {X : Type} [Group X] [Finite X] {p : ℕ}

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem le_sup_of_isSylowOf_of_relIndex_eq_pow [Finite G] {p : ℕ} [Fact p.Prime]
    {N C S : Subgroup G} (hCN : C ≤ N) (hS : IsSylowOf p S N) {n : ℕ}
    (hn : C.relIndex N = p ^ n) : N ≤ S ⊔ C := by
  have hBN : S ⊔ C ≤ N := sup_le hS.le hCN
  have h1 := Subgroup.relIndex_mul_relIndex C (S ⊔ C) N le_sup_right hBN
  have h2 := Subgroup.relIndex_mul_relIndex S (S ⊔ C) N le_sup_left hBN
  have hdvd : (S ⊔ C).relIndex N ∣ p ^ n := by
    rw [← hn, ← h1]
    exact Dvd.intro_left _ rfl
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
  have hS' := (isSylowOf_iff.mp hS).2.2
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [pow_zero] at hk
    exact Subgroup.relIndex_eq_one.mp hk
  · exfalso
    apply hS'
    rw [← h2, hk]
    exact Dvd.dvd.mul_left (dvd_pow_self p hkpos.ne') _

end CFSG.ABGTheoremB

namespace CFSG.GH72.G4b
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.Uniqueness.stage2_exists_isSylowOf_ge {p : ℕ} [Fact p.Prime] {R K : Subgroup G} (hRK : R ≤ K)
    (hR : IsPGroup p R) : ∃ Q, ABGLocalTools.IsSylowOf p Q K ∧ R ≤ Q := by
  obtain ⟨T, hT⟩ := (hR.comap_subtype (K := K)).exists_le_sylow
  exact ⟨(T : Subgroup K).map K.subtype, ⟨T, rfl⟩, fun r hr => ⟨⟨r, hRK hr⟩, hT hr, rfl⟩⟩

end CFSG.GH72.G4b

namespace CFSG.LargeExtraspecial.AschTI
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.CGT.PushingUpLit.SolKNA.isSylowOf_self_two {P : Subgroup G} (hP : IsPGroup 2 P) : IsSylowOf 2 P P :=
  isSylowOf_iff.mpr ⟨le_rfl, hP, by rw [Subgroup.relIndex_self]; norm_num⟩

end CFSG.LargeExtraspecial.AschTI

namespace CFSG.Wreathed.OriginalAllPrime
open CFSG.ABGLocalTools
open scoped commutatorElement Pointwise
variable {H : Type*} [Group H] [Finite H]

public theorem _root_.CFSG.GH72.G5a.isSylowOf_of_not_dvd_relIndex {p : ℕ} [Fact p.Prime] {P L K : Subgroup H}
    (hP : IsSylowOf p P L) (hLK : L ≤ K) (hdvd : ¬ p ∣ L.relIndex K) : IsSylowOf p P K := by
  rw [isSylowOf_iff] at hP ⊢
  obtain ⟨hPL, hPp, hPdvd⟩ := hP
  refine ⟨hPL.trans hLK, hPp, ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex P L K hPL hLK]
  intro h
  rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
  · exact hPdvd h
  · exact hdvd h

end CFSG.Wreathed.OriginalAllPrime

namespace CFSG.ComponentClassification.GHarris
open CFSG
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.CGT.Higman76.isSylowOf_coe_sylow (P : Sylow 2 G) : IsSylowOf 2 (P : Subgroup G) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isSylowOf_of_card le_top ?_
  rw [Sylow.card_eq_multiplicity, card_top]

end CFSG.ComponentClassification.GHarris

namespace CFSG.RankThree.PartTwo.Late
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)

public theorem ksm_exists_sylow_containing {X : Type} [Group X] [Finite X] {P : Subgroup X}
    {z : X} (hz : z ∈ P) (hpz : IsPGroup 2 (Subgroup.zpowers z)) :
    ∃ Q : Subgroup X, IsSylowOf 2 Q P ∧ z ∈ Q := by
  have hA : IsPGroup 2 ((Subgroup.zpowers z).subgroupOf P) := by
    rw [← Subgroup.comap_subtype]
    exact hpz.comap_subtype
  obtain ⟨Q', hQ'⟩ := IsPGroup.exists_le_sylow hA
  refine ⟨(Q' : Subgroup P).map P.subtype, ⟨Q', rfl⟩, ?_⟩
  exact Subgroup.mem_map.2
    ⟨⟨z, hz⟩, hQ' (Subgroup.mem_subgroupOf.2 (Subgroup.mem_zpowers z)), rfl⟩

end CFSG.RankThree.PartTwo.Late

namespace CFSG.RankThree.PartTwo.Late
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)

public theorem ksm_isSylow_top_of_odd_index {X : Type} [Group X] [Finite X] {P Q : Subgroup X}
    (hodd : ¬ 2 ∣ P.index) (hQ : IsSylowOf 2 Q P) : IsSylowOf 2 Q ⊤ := by
  rw [CFSG.ABGLocalTools.isSylowOf_iff] at hQ ⊢
  obtain ⟨hQP, hQ2, hQdvd⟩ := hQ
  refine ⟨le_top, hQ2, ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex Q P ⊤ hQP le_top, Subgroup.relIndex_top_right]
  intro h
  rcases (Nat.prime_two.dvd_mul).1 h with h1 | h1
  · exact hQdvd h1
  · exact hodd h1

end CFSG.RankThree.PartTwo.Late

namespace CFSG.RankThree.PartTwo.Late
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)

public theorem ksm_not_two_dvd_index {X : Type} [Group X] [Finite X] {P T : Subgroup X}
    (hT : IsSylowOf 2 T ⊤) (hTP : T ≤ P) : ¬ 2 ∣ P.index := by
  rw [CFSG.ABGLocalTools.isSylowOf_iff] at hT
  obtain ⟨-, -, hTdvd⟩ := hT
  intro h2
  apply hTdvd
  rw [← Subgroup.relIndex_mul_relIndex T P ⊤ hTP le_top, Subgroup.relIndex_top_right]
  exact Dvd.dvd.mul_left h2 _

end CFSG.RankThree.PartTwo.Late

namespace CFSG.CGT.PushingUpLit.LIT.Foote
open CFSG
open CFSG.ABGLocalTools
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ComponentClassification.Asc76.Sec4.ne_bot_of_even {T K : Subgroup G} (hT : IsSylowOf 2 T K)
    (hK : Even (Nat.card K)) : T ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hbot
  obtain ⟨-, -, hdvd⟩ := isSylowOf_iff.1 hT
  apply hdvd
  rw [hbot, Subgroup.relIndex_bot_left]
  exact even_iff_two_dvd.1 hK

end CFSG.CGT.PushingUpLit.LIT.Foote

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UCK.K332Route.K332_exists_sylow_mulEquiv {A G : Type} [Group A] [Group G] [Finite A] [Finite G]
    (ι : A →* G) (hι : Function.Injective ι)
    (hcard : (Nat.card G).factorization 3 = (Nat.card A).factorization 3) (P : Sylow 3 A) :
    ∃ Q : Sylow 3 G, Nonempty (↥(P : Subgroup A) ≃* ↥(Q : Subgroup G)) := by
  have hc : Nat.card ↥((P : Subgroup A).map ι) = 3 ^ (Nat.card G).factorization 3 := by
    rw [Subgroup.card_map_of_injective hι, Sylow.card_eq_multiplicity P, hcard]
  exact ⟨Sylow.ofCard _ hc, ⟨(Subgroup.equivMapOfInjective (P : Subgroup A) ι hι).trans
    (MulEquiv.subgroupCongr (Sylow.coe_ofCard _ hc).symm)⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.ComponentClassification.Asc75T4
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.ONanRec.exists_isSylowOf_of_le' {K X : Subgroup G} (hX : IsPGroup 2 X) (hXK : X ≤ K) :
    ∃ S : Subgroup G, IsSylowOf 2 S K ∧ X ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := (hX.comap_subtype (K := K)).exists_le_sylow
  refine ⟨(P : Subgroup K).map K.subtype, ⟨P, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hXK hx⟩, hP (show (⟨x, hXK hx⟩ : K) ∈ X.subgroupOf K from hx), rfl⟩

end CFSG.ComponentClassification.Asc75T4

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.ABGLocalTools
open Subgroup

public theorem m11_mem_of_normalizer_sylow {Y : Type*} [Group Y] [Finite Y] {p : ℕ}
    [Fact p.Prime] {S K : Subgroup Y} (hS : IsSylowOf p S K) {n : Y} (hnK : n ∈ K)
    (hnS : n ∈ normalizer (S : Set Y)) {k : ℕ} (hnk : n ^ p ^ k = 1) : n ∈ S := by
  set N : Subgroup Y := K ⊓ normalizer (S : Set Y) with hN
  have hSN : S ≤ N := le_inf hS.le Subgroup.le_normalizer
  have hNK : N ≤ K := inf_le_left
  have hnN : n ∈ N := ⟨hnK, hnS⟩
  have hSN' : IsSylowOf p S N := hS.of_le hSN hNK
  have hnorm : (S.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hSN).mpr inf_le_right
  have hidx : ¬ p ∣ S.relIndex N := (isSylowOf_iff.mp hSN').2.2
  have hcop : Nat.Coprime (p ^ k) (S.relIndex N) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hidx)
  set q : ↥N →* ↥N ⧸ S.subgroupOf N := QuotientGroup.mk' (S.subgroupOf N) with hq
  have h1 : orderOf (q ⟨n, hnN⟩) ∣ p ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    have : (⟨n, hnN⟩ : ↥N) ^ p ^ k = 1 :=
      Subtype.ext (by rw [SubgroupClass.coe_pow, OneMemClass.coe_one]; exact hnk)
    rw [this, map_one]
  have h2 : orderOf (q ⟨n, hnN⟩) ∣ S.relIndex N := by
    have := orderOf_dvd_natCard (q ⟨n, hnN⟩)
    rwa [← Subgroup.index_eq_card] at this
  have h3 : orderOf (q ⟨n, hnN⟩) = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have h4 : q ⟨n, hnN⟩ = 1 := orderOf_eq_one_iff.mp h3
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (⟨n, hnN⟩ : ↥N)).mp h4)

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.I414
open CFSG
open CFSG.ABGLocalTools

public theorem _root_.CFSG.SeitzReduction.RankOne.gmi_isSylowOf_top {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime] (P : Sylow r G) :
    IsSylowOf r (P : Subgroup G) ⊤ := by
  rw [isSylowOf_iff]
  exact ⟨le_top, P.isPGroup, by rw [Subgroup.relIndex_top_right]; exact P.not_dvd_index⟩

end CFSG.GH74.GLS.Stage2.Final.Thm6.I414

namespace CFSG.RankThree.PartTwo.Sec20.SimsStep2053
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
variable {H : Type*} [Group H] [Finite H] {Lb : Subgroup H} {Sb : Subgroup H}

public theorem _root_.CFSG.ComponentClassification.HarrisLit.L415.IsProd.isSylowOf_inf_E (hL : Lb.Normal) (hS : IsSylowOf 2 Sb ⊤) :
    IsSylowOf 2 (Sb ⊓ Lb) Lb := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hS.inf_of_le_normalizer le_top (Subgroup.normalizer_eq_top_iff.mpr hL).ge

end CFSG.RankThree.PartTwo.Sec20.SimsStep2053

namespace CFSG.GroupTheory
open CFSG.ABGLocalTools
open Subgroup

public theorem isSylowOf_top_exists {X : Type*} [Group X] [Finite X] {A : Subgroup X}
    (hA : IsSylowOf 2 A ⊤) : ∃ P : Sylow 2 X, (P : Subgroup X) = A := by
  obtain ⟨-, hP, hdvd⟩ := (isSylowOf_iff.mp hA)
  rw [Subgroup.relIndex_top_right] at hdvd
  exact ⟨hP.toSylow hdvd, hP.toSylow_coe hdvd⟩

end CFSG.GroupTheory

namespace CFSG
open Subgroup
variable {K : Type} [Group K] [Finite K]

public theorem card_sylow_inf_of_le (P : Sylow 2 K) {C : Subgroup K} (hPC : (P : Subgroup K) ≤ C) :
    Nat.card ↥((P : Subgroup K) ⊓ C) = 2 ^ (Nat.card ↥C).factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [inf_of_le_left hPC]
  have h := Sylow.card_eq_multiplicity (P.subtype hPC)
  rw [← h]
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).symm

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.Item2119End5Proof
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ComponentClassification.GMS78.IsSylowOf.exists_map_conj {p : ℕ} [Fact p.Prime] {P P' K : Subgroup G}
    (hP : IsSylowOf p P K) (hP' : IsSylowOf p P' K) :
    ∃ x ∈ K, P' = P.map (MulAut.conj x).toMonoidHom := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨Q', rfl⟩ := hP'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q Q'
  refine ⟨g, g.2, ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end CFSG.RankThree.PartTwo.Sec21.Item2119End5Proof

namespace CFSG.Holt
open scoped Nat
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem _root_.CFSG.exists_isPGroup_map_eq_of_le_map [Finite G] {p : ℕ} [Fact p.Prime] (ρ : G →* H)
    {K : Subgroup G} {R : Subgroup H} (hR : IsPGroup p R) (hRK : R ≤ K.map ρ) :
    ∃ P ≤ K, IsPGroup p P ∧ P.map ρ = R := by
  set L : Subgroup G := K ⊓ R.comap ρ
  let g : L →* R := (ρ.comp L.subtype).codRestrict R fun x => x.2.2
  have hf : Function.Surjective g := by
    rintro ⟨r, hr⟩
    obtain ⟨k, hk, rfl⟩ := hRK hr
    exact ⟨⟨k, hk, hr⟩, rfl⟩
  obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow p L))
  have htop : (T : Subgroup L).map g = ⊤ :=
    (T.mapSurjective hf).maximal_isPGroup.eq_of_ge (hR.to_subgroup ⊤) le_top |>.symm
  refine ⟨(T : Subgroup L).map L.subtype, ?_, T.isPGroup.map _, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2.1
  · rw [Subgroup.map_map]
    have : ρ.comp L.subtype = R.subtype.comp g := rfl
    rw [this, ← Subgroup.map_map, htop, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.Holt

namespace CFSG.Quasithin.F134.LieF4
open CFSG.ABGLocalTools
variable {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [Fact p.Prime]

public theorem isSylowOf_of_sylow (S : Sylow p Y) {Q : Subgroup Y} (hSQ : (S : Subgroup Y) ≤ Q) :
    IsSylowOf p (S : Subgroup Y) Q := by
  have hS : IsSylowOf p (S : Subgroup Y) ⊤ := isSylowOf_iff.2 ⟨le_top, S.isPGroup, by
    rw [Subgroup.relIndex_top_right]
    exact S.not_dvd_index⟩
  exact hS.of_le hSQ le_top

end CFSG.Quasithin.F134.LieF4

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16c7_isSylowOf_conj {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {P K : Subgroup X}
    (h : CFSG.ABGLocalTools.IsSylowOf p P K) {k : X} (hk : k ∈ K) :
    CFSG.ABGLocalTools.IsSylowOf p (P.map (MulAut.conj k).toMonoidHom) K := by
  have h1 := RankThreeUC.S15.kSecLift_isSylowOf_map h (MulAut.conj k).toMonoidHom
  have h2 : K.map (MulAut.conj k).toMonoidHom = K :=
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hk)
  rwa [h2] at h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GH74.GLS.C3.Layer1.P34Real
open Subgroup
open CFSG
open CFSG.ABGLocalTools
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem exists_equiv_of_isSylowOf {N A B : Subgroup G} (hA : IsSylowOf 2 A N)
    (hB : IsSylowOf 2 B N) : Nonempty (↥A ≃* ↥B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S₁, hS₁⟩ := hA.exists_sylow_eq_subgroupOf
  obtain ⟨S₂, hS₂⟩ := hB.exists_sylow_eq_subgroupOf
  let e : ↥(S₁ : Subgroup ↥N) ≃* ↥(S₂ : Subgroup ↥N) := Sylow.equiv S₁ S₂
  let eA : ↥(A.subgroupOf N) ≃* ↥A := Subgroup.subgroupOfEquivOfLe hA.le
  let eB : ↥(B.subgroupOf N) ≃* ↥B := Subgroup.subgroupOfEquivOfLe hB.le
  exact ⟨eA.symm.trans ((MulEquiv.subgroupCongr hS₁.symm).trans
    (e.trans ((MulEquiv.subgroupCongr hS₂).trans eB)))⟩

end CFSG.GH74.GLS.C3.Layer1.P34Real

namespace CFSG.OddStandard.ONan76
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.EvenBN.Common.SwapUnique.exists_mem_conj_iff_of_isSylowOf {K P P' : Subgroup G} (hP : IsSylowOf 2 P K) (hP' : IsSylowOf 2 P' K) :
    ∃ c ∈ K, ∀ x : G, x ∈ P' ↔ c * x * c⁻¹ ∈ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hcK, hc⟩ := GH72.Sec3Setting.exists_conj_le_of_isSylowOf_poly hP hP'.le hP'.isPGroup
  have hle : P'.map (MulAut.conj c).toMonoidHom ≤ P := by
    rintro _ ⟨q, hq, rfl⟩
    exact hc q hq
  have heq : P'.map (MulAut.conj c).toMonoidHom = P :=
    eq_of_le_of_card_ge hle (by
      rw [card_map_of_injective (MulAut.conj c).injective, hP.card_eq, hP'.card_eq])
  refine ⟨c, hcK, fun x => ⟨fun hx => hc x hx, fun hx => ?_⟩⟩
  rw [← heq] at hx
  obtain ⟨q, hq, hqx⟩ := hx
  have : q = x := by
    have h := congrArg (fun y => c⁻¹ * y * c) hqx
    simpa [mul_assoc] using h
  rwa [← this]

end CFSG.OddStandard.ONan76

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf isSylowOf_of_card)
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ABGTheoremB.isSylowOf_map_conj' [Finite G] {p : ℕ} [Fact p.Prime] {P X : Subgroup G}
    (hP : IsSylowOf p P X) {h : G} (hh : h ∈ normalizer (X : Set G)) :
    IsSylowOf p (P.map (MulAut.conj h).toMonoidHom) X := by
  refine isSylowOf_of_card ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_normalizer_iff.mp hh y).mp (hP.le hy)
  · rw [card_map_of_injective (MulAut.conj h).injective]
    exact hP.card_eq

end CFSG.Quasithin.H13.NQRigid

namespace CFSG.RankThree.PartTwo.Sec11.R2No

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.kSecLift_exists_conj_mem {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {W R : Subgroup G} (hR : CFSG.ABGLocalTools.IsSylowOf p R W) {w : G} (hw : w ∈ W)
    (hw3 : ∃ k : ℕ, w ^ p ^ k = 1) : ∃ g ∈ W, g * w * g⁻¹ ∈ R := by
  obtain ⟨k, hk⟩ := hw3
  obtain ⟨Q, hQ⟩ := hR
  obtain ⟨x, hxw⟩ : ∃ x : W, (x : G) = w := ⟨⟨w, hw⟩, rfl⟩
  have hxk : x ^ p ^ k = 1 := Subtype.ext (by simpa [hxw] using hk)
  have hpp : p.Prime := Fact.out
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hpp).mp (orderOf_dvd_of_pow_eq_one hxk)
  have hP : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers]; exact hm)
  obtain ⟨Q', hQ'⟩ := hP.exists_le_sylow
  have hxQ' : x ∈ (Q' : Subgroup W) := hQ' (Subgroup.mem_zpowers x)
  have hex : ∃ g : W, g • Q' = Q := MulAction.IsPretransitive.exists_smul_eq Q' Q
  obtain ⟨g, hg⟩ := hex
  have hmem : MulAut.conj g • x ∈ (Q : Subgroup W) := by
    rw [← hg, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (Q' : Subgroup W) hxQ'
  have hmem' : g * x * g⁻¹ ∈ (Q : Subgroup W) := hmem
  refine ⟨(g : G), g.2, ?_⟩
  rw [← hQ, Subgroup.mem_map]
  exact ⟨g * x * g⁻¹, hmem', by simp [hxw]⟩

end CFSG.RankThree.PartTwo.Sec11.R2No

namespace CFSG.ComponentClassification.Asc76.Sec4
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Off.exists_isSylowOf_of_le {p : ℕ} [Fact p.Prime] {Q K : Subgroup G} (hQ : IsPGroup p Q)
    (hQK : Q ≤ K) : ∃ P, IsSylowOf p P K ∧ Q ≤ P := by
  obtain ⟨P, hP⟩ := (hQ.comap_subtype (K := K)).exists_le_sylow
  refine ⟨(P : Subgroup K).map K.subtype, ⟨P, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hQK hx⟩, hP hx, rfl⟩

end CFSG.ComponentClassification.Asc76.Sec4

namespace CFSG.ComponentClassification.Foote47L216
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public lemma d8lift_exists_invariant_sylow {X T : Subgroup G} (hT : IsPGroup 2 T)
    (hTX : T ≤ Subgroup.normalizer (X : Set G)) :
    ∃ Q : Subgroup G, IsSylowOf 2 Q X ∧ T ≤ Subgroup.normalizer (Q : Set G) := by
  have hXT : X ⊔ T ≤ Subgroup.normalizer (X : Set G) :=
    sup_le Subgroup.le_normalizer hTX
  obtain ⟨S, hS, hTS⟩ := GH74.GLS.C3.Layer1.Bk.exists_isSylowOf_ge_two hT (le_sup_right : T ≤ X ⊔ T)
  refine ⟨S ⊓ X, hS.inf_of_le_normalizer le_sup_left hXT, fun s hs => ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hsS : s ∈ S := hTS hs
  have h1 := (Subgroup.mem_normalizer_iff.1 (Subgroup.le_normalizer (H := S) hsS)) x
  have h2 := (Subgroup.mem_normalizer_iff.1 (hTX hs)) x
  simp only [Subgroup.mem_inf]
  rw [h1, h2]

end CFSG.ComponentClassification.Foote47L216

namespace CFSG.RankThree.PartTwo.Sec20.Res3
open CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.frob4P_sylow_conj {p : ℕ} [Fact p.Prime] {T M S : Subgroup G}
    (hT : CFSG.ABGLocalTools.IsSylowOf p T M) (hSM : S ≤ M) (hS : IsPGroup p S) :
    ∃ m ∈ M, ∀ s ∈ S, m * s * m⁻¹ ∈ T := by
  obtain ⟨Q, hQ⟩ := (hS.comap_subtype (K := M)).exists_le_sylow
  obtain ⟨m, hmM, hm⟩ := Quasithin.SteinbergBS.isSylowOf_exists_map_conj
    (⟨Q, rfl⟩ : CFSG.ABGLocalTools.IsSylowOf p ((Q : Subgroup M).map M.subtype) M) hT
  refine ⟨m, hmM, fun s hs => ?_⟩
  rw [hm]
  exact ⟨s, ⟨⟨s, hSM hs⟩, hQ hs, rfl⟩, rfl⟩

end CFSG.RankThree.PartTwo.Sec20.Res3

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.exists_subgroup_card_four {B : Subgroup G} (hB : IsPGroup 2 B) (h4 : 4 ≤ Nat.card B) :
    ∃ F : Subgroup G, F ≤ B ∧ Nat.card F = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2) (G := ↥B)).mp hB
  have hk2 : 2 ≤ k := by
    by_contra h
    push Not at h
    interval_cases k <;> simp_all
  have hdvd : 2 ^ 2 ∣ Nat.card B := by
    rw [hk]
    exact pow_dvd_pow 2 hk2
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  refine ⟨H.map B.subtype, map_subtype_le H, ?_⟩
  rw [card_map_of_injective B.subtype_injective, hH]
  norm_num

end CFSG

namespace CFSG.GH74.Generic.BProg.B2.SD.TwoA7Term
open CFSG
open CFSG.ABGLocalTools
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_of_isSylowOf_of_central {C Q : Subgroup G} (hQ : IsSylowOf 2 Q C) {z : G}
    (hzC : z ∈ C) (hz2 : orderOf z = 2) (hcen : ∀ c ∈ C, c * z = z * c) : z ∈ Q := by
  obtain ⟨S, hS⟩ := hQ
  have hzc : (⟨z, hzC⟩ : ↥C) ∈ Subgroup.center ↥C := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hcen g g.2)
  have hN : (zpowers (⟨z, hzC⟩ : ↥C)).Normal := normal_of_le_center (zpowers_le.2 hzc)
  have hz2' : orderOf (⟨z, hzC⟩ : ↥C) = 2 := by
    rw [Subgroup.orderOf_mk]
    exact hz2
  have hp : IsPGroup 2 (zpowers (⟨z, hzC⟩ : ↥C)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz2', pow_one])
  have hle := IsPGroup.le_sylow_of_normal hp S
  rw [← hS]
  exact ⟨⟨z, hzC⟩, hle (mem_zpowers _), rfl⟩

end CFSG.GH74.Generic.BProg.B2.SD.TwoA7Term

namespace CFSG.ComponentClassification.HSDihedral
open CFSG
open Subgroup
open CFSG.ABGLocalTools
variable {X : Type} [Group X]

public theorem mem_of_isSylowOf_centralizer [Finite X] {t : X} (ht : orderOf t = 2) {S : Subgroup X}
    (hS : IsSylowOf 2 S (centralizer ({t} : Set X))) : t ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht2 : IsPGroup 2 (zpowers t) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, ht, pow_one]
  have hle : zpowers t ≤ normalizer (S : Set X) := by
    rw [zpowers_le]
    refine Subgroup.centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun s hs => ?_)
    exact mem_centralizer_singleton_iff.mp (hS.le hs)
  have hsup : IsPGroup 2 (S ⊔ zpowers t : Subgroup X) :=
    hS.isPGroup.to_sup_of_normal_left' ht2 hle
  have htH : zpowers t ≤ centralizer ({t} : Set X) := by
    rw [zpowers_le]
    exact mem_centralizer_singleton_iff.mpr rfl
  have heq := hS.eq_of_le le_sup_left (sup_le hS.le htH) hsup
  rw [← heq]
  exact mem_sup_right (mem_zpowers t)

end CFSG.ComponentClassification.HSDihedral

namespace CFSG.RankThree.PartTwo.Sec12.Gap125NonCentralBar
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec14.Ronan148D.exists_isSylowOf_ge {P K : Subgroup G} (hPK : P ≤ K) (hP : IsPGroup 3 P) :
    ∃ Q : Subgroup G, IsSylowOf 3 Q K ∧ P ≤ Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ⟩ := (hP.comap_subtype (K := K)).exists_le_sylow
  refine ⟨(Q : Subgroup K).map K.subtype, ⟨Q, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hPK hx⟩, hQ (Subgroup.mem_subgroupOf.mpr hx), rfl⟩

end CFSG.RankThree.PartTwo.Sec12.Gap125NonCentralBar

namespace CFSG.RankThree.PartTwo.Sec9
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)

public theorem exists_sylow_coe_eq {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {P : Subgroup X} (h : IsSylowOf p P ⊤) : ∃ Q : Sylow p X, (Q : Subgroup X) = P :=
  ⟨Sylow.ofCard P (by rw [h.card_eq, Subgroup.card_top]), Sylow.coe_ofCard _ _⟩

end CFSG.RankThree.PartTwo.Sec9

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
open Subgroup
open CFSG.ABGLocalTools

public theorem exists_sylow_inf_normal {X : Type} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    (K : Subgroup X) [K.Normal] (R : Sylow p X) :
    ∃ P : Sylow p K, (P : Subgroup K).map K.subtype = (R : Subgroup X) ⊓ K := by
  have hRX : IsSylowOf p (R : Subgroup X) (⊤ : Subgroup X) := by
    rw [isSylowOf_iff]
    refine ⟨le_top, R.isPGroup, ?_⟩
    rw [Subgroup.relIndex_top_right]
    exact R.not_dvd_index
  have hRK := hRX.inf_of_le_normalizer (N := K) le_top (by
    intro x _
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top x)
  exact hRK

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

namespace CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar
open CFSG.ABGLocalTools

public theorem exists_conj_mem_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H R T : Subgroup G} (hR : IsSylowOf p R H) (hTH : T ≤ H) (hT : IsPGroup p T) :
    ∃ h ∈ H, ∀ x ∈ T, h⁻¹ * x * h ∈ R := by
  have : Finite (Sylow p G) :=
    Finite.of_injective (fun P : Sylow p G => ((P : Subgroup G) : Set G))
      fun P Q hPQ => Sylow.ext (SetLike.coe_injective hPQ)
  obtain ⟨Q0, hQ0⟩ := hR
  obtain ⟨S, hS⟩ := IsPGroup.exists_le_sylow (hT.comap_subtype (K := H))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q0 S
  refine ⟨(g : G), g.2, fun x hx => ?_⟩
  have hxS : (⟨x, hTH hx⟩ : H) ∈ (S : Subgroup H) :=
    hS (show (⟨x, hTH hx⟩ : H) ∈ T.comap H.subtype from hx)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxS
  rw [← hQ0]
  exact Subgroup.mem_map.mpr
    ⟨(MulAut.conj g)⁻¹ • (⟨x, hTH hx⟩ : H), hxS, by simp⟩

end CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C.NineSettingGen
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Proof158Inner.exists_conj_le_of_isSylowOf {p : ℕ} [Fact p.Prime] {P K U : Subgroup G}
    (hP : CFSG.ABGLocalTools.IsSylowOf p P K) (hU : IsPGroup p U) (hUK : U ≤ K) :
    ∃ x ∈ K, U.map (MulAut.conj x).toMonoidHom ≤ P := by
  classical
  obtain ⟨S, hSP⟩ := hP
  obtain ⟨S', hS'⟩ := (hU.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq K S S'
  refine ⟨((m⁻¹ : K) : G), (m⁻¹).2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (⟨t, hUK ht⟩ : K) ∈ (S' : Subgroup K) := hS' (Subgroup.mem_subgroupOf.mpr ht)
  rw [← hm, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨y, hy, hyt⟩ := h1
  have hyt' : (m : G) * (y : G) * (m : G)⁻¹ = t := by
    have := congrArg Subtype.val hyt
    simpa [MulAut.smul_def, MulAut.conj_apply] using this
  have hyP : (y : G) ∈ P := by
    rw [← hSP]
    exact ⟨y, hy, rfl⟩
  have : (MulAut.conj ((m⁻¹ : K) : G)).toMonoidHom t = (y : G) := by
    rw [← hyt']
    simp [mul_assoc]
  rw [this]
  exact hyP

end CFSG.LocalAnalysis.RankThreeUC.AGL81C.NineSettingGen

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup
open CFSG.ABGLocalTools
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_map_conj {T Y : Subgroup G} (hT : IsSylowOf 2 T Y) (g : G) :
    IsSylowOf 2 (T.map (MulAut.conj g).toMonoidHom) (Y.map (MulAut.conj g).toMonoidHom) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isSylowOf_of_card (map_mono hT.le) ?_
  rw [Subgroup.card_map_of_injective (MulAut.conj g).injective,
    Subgroup.card_map_of_injective (MulAut.conj g).injective, hT.card_eq]

end CFSG.ComponentClassification.FooteLit

namespace CFSG.LocalAnalysis.RankFourTheoremC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_map_conj {p : ℕ} [Fact p.Prime] {S Y : Subgroup G}
    (h : CFSG.ABGLocalTools.IsSylowOf p S Y) (g : G) :
    CFSG.ABGLocalTools.IsSylowOf p (S.map (MulAut.conj g).toMonoidHom)
      (Y.map (MulAut.conj g).toMonoidHom) := by
  refine CFSG.ABGLocalTools.isSylowOf_of_card (Subgroup.map_mono h.le) ?_
  rw [card_map_of_injective (MulAut.conj g).injective,
    card_map_of_injective (MulAut.conj g).injective, h.card_eq]

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.ComponentClassification.GHarris
open CFSG
open Subgroup
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_conj_le_of_isSylowOf {K P Q : Subgroup G} (hP : IsSylowOf 2 P K) (hQK : Q ≤ K)
    (hQ : IsPGroup 2 Q) : ∃ c ∈ K, ∀ q ∈ Q, c * q * c⁻¹ ∈ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P₀, hP₀⟩ := hP.exists_sylow_eq_subgroupOf
  have hQ' : IsPGroup 2 (Q.subgroupOf K) := hQ.comap_subtype
  obtain ⟨R, hR⟩ := hQ'.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq K R P₀
  refine ⟨c, c.2, fun q hq => ?_⟩
  have h1 : MulAut.conj c • (⟨q, hQK hq⟩ : K) ∈ MulAut.conj c • (R : Subgroup K) :=
    smul_mem_pointwise_smul _ (MulAut.conj c) (R : Subgroup K) (hR (mem_subgroupOf.mpr hq))
  rw [← Sylow.coe_subgroup_smul, hc, hP₀, mem_subgroupOf] at h1
  exact h1

end CFSG.ComponentClassification.GHarris

namespace CFSG.GH74.Generic.BProg.B2.T3Sect13Aux
open Subgroup
open scoped Pointwise

public theorem exists_conj_le_sylow {X : Type*} [Group X] [Finite X] {E : Subgroup X}
    (hE : IsPGroup 2 E) (P : Sylow 2 X) :
    ∃ g : X, E.map (MulAut.conj g).toMonoidHom ≤ P := by
  obtain ⟨Q, hQ⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X Q P
  refine ⟨g, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : MulAut.conj g • y ∈ MulAut.conj g • (Q : Subgroup X) :=
    Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) (Q : Subgroup X) (hQ hy)
  rw [← Sylow.coe_subgroup_smul, hg] at h1
  exact h1

end CFSG.GH74.Generic.BProg.B2.T3Sect13Aux

namespace CFSG.GH74.AS16.E2

public theorem isSylowOf_top {G : Type*} [Group G] [Finite G] (T : Sylow 2 G) :
    CFSG.ABGLocalTools.IsSylowOf 2 (T : Subgroup G) ⊤ := by
  rw [CFSG.ABGLocalTools.isSylowOf_iff]
  refine ⟨le_top, T.isPGroup, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact T.not_dvd_index

end CFSG.GH74.AS16.E2

namespace CFSG.ComponentClassification.AschbacherTheorem5.SevenFour
open CFSG.ABGLocalTools
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec18.Item1810Proof.exists_isSylowOf_ge {p : ℕ} [Fact p.Prime] {Q K : Subgroup G} (hQK : Q ≤ K)
    (hQ : IsPGroup p Q) : ∃ P : Subgroup G, IsSylowOf p P K ∧ Q ≤ P := by
  have hQ' : IsPGroup p (Q.subgroupOf K) := hQ.comap_subtype
  obtain ⟨S, hS⟩ := hQ'.exists_le_sylow
  refine ⟨(S : Subgroup K).map K.subtype, ⟨S, rfl⟩, ?_⟩
  intro x hx
  exact ⟨⟨x, hQK hx⟩, hS (Subgroup.mem_subgroupOf.mpr hx), rfl⟩

end CFSG.ComponentClassification.AschbacherTheorem5.SevenFour

namespace CFSG.ComponentClassification.HarrisLit.T1
open CFSG
open Subgroup
open CFSG.ABGLocalTools
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.EvenSporTransfer.exists_isSylowOf_ge {K B : Subgroup X} (hBK : B ≤ K) (hB : IsPGroup 2 B) :
    ∃ P : Subgroup X, IsSylowOf 2 P K ∧ B ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS⟩ := (hB.comap_of_injective K.subtype K.subtype_injective :
    IsPGroup 2 (B.subgroupOf K)).exists_le_sylow
  exact ⟨(S : Subgroup ↥K).map K.subtype, ⟨S, rfl⟩, fun b hb => ⟨⟨b, hBK hb⟩, hS hb, rfl⟩⟩

end CFSG.ComponentClassification.HarrisLit.T1

namespace CFSG.ComponentClassification.AschbacherTheorem3.FourEight
open CFSG.ABGLocalTools
variable {X : Type} [Group X] [Finite X]

public theorem le_of_isSylowOf_of_normal {E S K : Subgroup X} (hS : IsSylowOf 2 S K) (hE : IsPGroup 2 E)
    (hEK : E ≤ K) (hN : K ≤ Subgroup.normalizer (E : Set X)) : E ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsup : IsPGroup 2 (S ⊔ E : Subgroup X) :=
    IsPGroup.to_sup_of_normal_right' hS.isPGroup hE (hS.le.trans hN)
  have heq := hS.eq_of_le le_sup_left (sup_le hS.le hEK) hsup
  exact le_sup_right.trans heq.le

end CFSG.ComponentClassification.AschbacherTheorem3.FourEight

namespace CFSG.LocalAnalysis.EvenBN.G2.LocalN60FourAux
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf)
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem exists_isSylowOf_ge {A B : Subgroup G} (hAB : A ≤ B) (hA : IsPGroup 2 A) :
    ∃ V : Subgroup G, IsSylowOf 2 V B ∧ A ≤ V := by
  obtain ⟨Q, hQ⟩ := IsPGroup.exists_le_sylow (hA.comap_subtype (K := B))
  refine ⟨(Q : Subgroup B).map B.subtype, ⟨Q, rfl⟩, fun a ha => ?_⟩
  exact ⟨⟨a, hAB ha⟩, hQ (mem_subgroupOf.2 ha), rfl⟩

end CFSG.LocalAnalysis.EvenBN.G2.LocalN60FourAux

namespace CFSG.ComponentClassification.Asc76.Sec5
open Subgroup
open CFSG.ABGLocalTools
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem card_le_of_isSylowOf {P Q H : Subgroup G} (hP : IsSylowOf 2 P H) (hQH : Q ≤ H)
    (hQ : IsPGroup 2 Q) : Nat.card Q ≤ Nat.card P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, hQS⟩ := RankThree.GF2n.Parrott.lemma34_exists_isSylowOf_ge hQH hQ
  rw [hP.card_eq, ← hS.card_eq]
  exact card_le_of_le hQS

end CFSG.ComponentClassification.Asc76.Sec5

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open scoped commutatorElement
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G]

public lemma exists_sylow_coe_eq_of_isSylowOf_top {r : ℕ} [Fact r.Prime] {S : Subgroup G}
    (hS : IsSylowOf r S ⊤) : ∃ P : Sylow r G, (P : Subgroup G) = S := by
  obtain ⟨-, hpg, hdvd⟩ := CFSG.ABGLocalTools.isSylowOf_iff.mp hS
  rw [Subgroup.relIndex_top_right] at hdvd
  exact ⟨hpg.toSylow hdvd, IsPGroup.toSylow_coe hpg hdvd⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Cl
open CFSG.ABGLocalTools
open Subgroup
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {P : Subgroup G}

public theorem isSylowOf_subgroupOf (hs : IsSylowOf 3 P M) : IsSylowOf 3 (P.subgroupOf M) ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← isSylowOf_map_subtype_iff M, subgroupOf_map_subtype, inf_eq_left.mpr hs.le,
    ← MonoidHom.range_eq_map, range_subtype]
  exact hs

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Cl

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec8.Fin81.ModelCfg
open Subgroup
open CFSG
variable {Gs : Type} [Group Gs]

public theorem isSylowOf_of_le [Finite Gs] (S : Sylow 2 Gs) {K : Subgroup Gs}
    (hSK : (S : Subgroup Gs) ≤ K) : CFSG.ABGLocalTools.IsSylowOf 2 (S : Subgroup Gs) K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : CFSG.ABGLocalTools.IsSylowOf 2 (S : Subgroup Gs) ⊤ := by
    rw [CFSG.ABGLocalTools.isSylowOf_iff]
    refine ⟨le_top, S.isPGroup, ?_⟩
    rw [Subgroup.relIndex_top_right]
    exact S.not_dvd_index
  exact htop.of_le hSK le_top

end CFSG.GH74.GLS.Stage1.Thm3.Sec8.Fin81.ModelCfg

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
variable {p : ℕ}

public theorem sylow_subgroupOf {G : Type*} [Group G] [Finite G] [Fact p.Prime] (P : Sylow p G)
    {M : Subgroup G} (hPM : (P : Subgroup G) ≤ M) :
    ∃ T : Sylow p M, (T : Subgroup M) = (P : Subgroup G).subgroupOf M := by
  have h : CFSG.ABGLocalTools.IsSylowOf p (P : Subgroup G) M := by
    rw [CFSG.ABGLocalTools.isSylowOf_iff]
    exact ⟨hPM, P.isPGroup, fun h =>
      P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le hPM))⟩
  exact h.exists_sylow_eq_subgroupOf

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

namespace CFSG.LocalAnalysis.EvenBN.TwoF4
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf isSylowOf_iff isSylowOf_of_card)
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem card_le_of_isSylowOf [Finite X] {p : ℕ} [Fact p.Prime] {P K Q : Subgroup X}
    (hP : IsSylowOf p P K) (hQK : Q ≤ K) (hQ : IsPGroup p Q) : Nat.card Q ≤ Nat.card P := by
  have hQ' : IsPGroup p (Q.subgroupOf K) := hQ.comap_subtype
  obtain ⟨S, hS⟩ := hQ'.exists_le_sylow
  have h1 : Nat.card (Q.subgroupOf K) ≤ Nat.card S := Subgroup.card_le_of_le hS
  rw [Nat.card_congr (subgroupOfEquivOfLe hQK).toEquiv, Sylow.card_eq_multiplicity] at h1
  rw [hP.card_eq]
  exact h1

end CFSG.LocalAnalysis.EvenBN.TwoF4

namespace CFSG.Semidihedral.FixedCoreNontrivial.Positive
open scoped Pointwise
open CFSG.ABGLocalTools (IsSylowOf isSylowOf_of_card)
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.GMS78.RuNR.exists_isSylowOf_ge_of_le [Finite G] {p : ℕ} [Fact p.Prime] {X K : Subgroup G} (hXK : X ≤ K)
    (hX : IsPGroup p X) : ∃ P : Subgroup G, IsSylowOf p P K ∧ X ≤ P := by
  obtain ⟨S, hS⟩ := (hX.comap_subtype (K := K)).exists_le_sylow
  refine ⟨(S : Subgroup K).map K.subtype, ⟨S, rfl⟩, fun x hx => ?_⟩
  exact ⟨⟨x, hXK hx⟩, hS hx, rfl⟩

end CFSG.Semidihedral.FixedCoreNontrivial.Positive

namespace CFSG.OddStandard.ChengHeld
open Subgroup
open CFSG.ABGLocalTools (IsSylowOf)
open scoped Pointwise

public theorem isSylowOf_map {K H : Type*} [Group K] [Finite K] [Group H] {P L : Subgroup K}
    (h : IsSylowOf 2 P L) (f : K →* H) : IsSylowOf 2 (P.map f) (L.map f) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, rfl⟩ := h
  refine ⟨Q.mapSurjective (f.subgroupMap_surjective L), ?_⟩
  rw [Sylow.coe_mapSurjective, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.OddStandard.ChengHeld

namespace CFSG.GH74.GLS.C3.Layer1.Thm1
open Subgroup
open CFSG
open CFSG.ABGLocalTools

public theorem isSylowOf_of_le {G : Type} [Group G] [Finite G] {P X K : Subgroup G}
    (hPK : IsSylowOf 2 P K) (hPX : P ≤ X) (hXK : X ≤ K) : IsSylowOf 2 P X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isSylowOf_iff] at hPK ⊢
  obtain ⟨-, hP2, hdvd⟩ := hPK
  refine ⟨hPX, hP2, fun h => hdvd ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex P X K hPX hXK]
  exact h.mul_right _

end CFSG.GH74.GLS.C3.Layer1.Thm1

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2012
open Subgroup
open CFSG
variable {X : Type} [Group X]

omit [Group X] in
public theorem isSylowOf_subgroupOf [Group X] [Finite X] {N Sb : Subgroup X} (h : CFSG.ABGLocalTools.IsSylowOf 2 Sb N) :
    CFSG.ABGLocalTools.IsSylowOf 2 (Sb.subgroupOf N) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hSN, hSp, hidx⟩ := CFSG.ABGLocalTools.isSylowOf_iff.1 h
  rw [CFSG.ABGLocalTools.isSylowOf_iff]
  refine ⟨le_top, hSp.of_equiv (Subgroup.subgroupOfEquivOfLe hSN).symm, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact hidx

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2012
