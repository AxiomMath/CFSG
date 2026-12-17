module

public import Mathlib.GroupTheory.PGroup
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.IndexNormal

public section

namespace CFSG

variable (p : ℕ) (G : Type*) [Group G]

theorem pCore_eq_iSup :
    pCore p G = ⨆ (N : Subgroup G) (_ : N.Normal) (_ : IsPGroup p N), N := by
  unfold pCore
  rw [sSup_eq_iSup]
  apply le_antisymm
  · exact iSup₂_le fun N hN => le_iSup₂_of_le N hN.1 (le_iSup_of_le hN.2 le_rfl)
  · exact iSup₂_le fun N hN => iSup_le fun hN' => le_iSup₂_of_le N ⟨hN, hN'⟩ le_rfl

end CFSG

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

public lemma pred_dvd_sq_sub_one (q : ℕ) : q - 1 ∣ q ^ 2 - 1 := by
  refine ⟨q + 1, ?_⟩
  change q ^ 2 - 1 ^ 2 = (q - 1) * (q + 1)
  rw [Nat.sq_sub_sq]
  ring

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H301.eq_bot_of_perfect_of_isPGroup' {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    {R : Subgroup Q} (hR : IsPGroup p R) (hperf : ⁅R, R⁆ = R) : R = ⊥ := by
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries R).1 hR.isNilpotent
  have h : ∀ k, R.lowerCentralSeries k = R := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.lowerCentralSeries_succ, ih, hperf]
  rw [← h n, hn]

end CFSG.LocalAnalysis.GLTheoremA.S8.L84

namespace CFSG.Monster.GMS.S37
variable {G : Type*} [Group G]

public theorem _root_.CFSG.card_mul_card_le_card_inf_mul_card_of_le [Finite G] {A B L : Subgroup G} (hA : A ≤ L) (hB : B ≤ L) :
    Nat.card A * Nat.card B ≤ Nat.card ↥(A ⊓ B) * Nat.card L := by
  have h1 := Subgroup.relIndex_inf_le (H := A) (K := B) (L := L)
  have eA : A.relIndex L * Nat.card A = Nat.card L := by
    have := Subgroup.relIndex_mul_card A L
    rwa [inf_eq_left.mpr hA] at this
  have eB : B.relIndex L * Nat.card B = Nat.card L := by
    have := Subgroup.relIndex_mul_card B L
    rwa [inf_eq_left.mpr hB] at this
  have eAB : (A ⊓ B).relIndex L * Nat.card ↥(A ⊓ B) = Nat.card L := by
    have := Subgroup.relIndex_mul_card (A ⊓ B) L
    rwa [inf_eq_left.mpr (inf_le_left.trans hA)] at this
  have hL : 0 < Nat.card L := Nat.card_pos
  have h2 : Nat.card L * (Nat.card A * Nat.card B) ≤
      Nat.card L * (Nat.card ↥(A ⊓ B) * Nat.card L) :=
    calc Nat.card L * (Nat.card A * Nat.card B)
        = ((A ⊓ B).relIndex L * Nat.card ↥(A ⊓ B)) * (Nat.card A * Nat.card B) := by rw [eAB]
      _ ≤ ((A.relIndex L * B.relIndex L) * Nat.card ↥(A ⊓ B)) * (Nat.card A * Nat.card B) := by
          gcongr
      _ = (A.relIndex L * Nat.card A) * (B.relIndex L * Nat.card B) * Nat.card ↥(A ⊓ B) := by
          ring
      _ = Nat.card L * (Nat.card ↥(A ⊓ B) * Nat.card L) := by rw [eA, eB]; ring
  exact Nat.le_of_mul_le_mul_left h2 hL

end CFSG.Monster.GMS.S37

namespace CFSG.CGT.Foote81L6
open Subgroup
variable {G : Type*} [Group G]

end CFSG.CGT.Foote81L6

namespace CFSG.EvenSporadicStandard.Co2Std.Exclusion

public theorem mulAut_congr_symm {A A' : Type*} [Group A] [Group A'] (e : A ≃* A') :
    (MulAut.congr e).symm = MulAut.congr e.symm := by
  ext f a
  rfl

end CFSG.EvenSporadicStandard.Co2Std.Exclusion

namespace CFSG.Quasithin.B6
variable {G : Type*} [Group G]

public theorem _root_.CFSG.r5e_mem_normalizer_of_conj {g : G} {S : Subgroup G} (h1 : ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (h2 : ∀ x ∈ S, g⁻¹ * x * g ∈ S) : g ∈ Subgroup.normalizer (S : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨h1 x, fun hx => by simpa [mul_assoc] using h2 _ hx⟩

end CFSG.Quasithin.B6

namespace CFSG.RankThree.PartTwo.KFacts.KF430ONProof

public theorem card_sup_inf_of_normal {X : Type*} [Group X] (A B : Subgroup X) [A.Normal] :
    Nat.card (A ⊔ B : Subgroup X) * Nat.card (A ⊓ B : Subgroup X) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.relIndex_mul_card (H := A) (K := A ⊔ B)
  rw [Subgroup.relIndex_sup_left, inf_eq_left.mpr le_sup_left] at h1
  have h2 := Subgroup.relIndex_mul_card (H := A) (K := B)
  rw [← h1, ← h2]
  ring

end CFSG.RankThree.PartTwo.KFacts.KF430ONProof

namespace CFSG.Quasithin.Vol2.Ch10.SecC
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG

public theorem sd_center_eq_bot_of_simple {Q : Type*} [Group Q] (hs : IsSimpleGroup Q)
    (hnc : ∃ a b : Q, a * b ≠ b * a) : Subgroup.center Q = ⊥ := by
  obtain ⟨x, y, hxy⟩ := hnc
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
  · exact h
  · exact absurd (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top y) x) hxy

end CFSG

namespace CFSG.LocalCores
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LargeEvenClassification.Helpers.subgroup_map_inverse_mulEquiv {H : Type*} [Group H] (f : G ≃* H) (K : Subgroup G) :
    (K.map f.toMonoidHom).map f.symm.toMonoidHom = K := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id K
  ext x
  simp

end CFSG.LocalCores

namespace CFSG.Quasithin.LRed5

public theorem _root_.CFSG.RankThree.PartTwo.Sec18.isPGroup_quotient_of_sup_eq_top189 {X : Type*} [Group X] {N T₁ : Subgroup X} [N.Normal]
    (hsup : N ⊔ T₁ = ⊤) (hT₁ : IsPGroup 2 T₁) : IsPGroup 2 (X ⧸ N) := by
  have hs : Function.Surjective ((QuotientGroup.mk' N).comp T₁.subtype) := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N c
    have hg : g ∈ N ⊔ T₁ := by rw [hsup]; exact Subgroup.mem_top g
    obtain ⟨n, hn, t, ht, hnt⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    refine ⟨⟨t, ht⟩, ?_⟩
    show QuotientGroup.mk' N t = QuotientGroup.mk' N g
    have h1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    rw [← hnt, map_mul, h1, one_mul]
  exact hT₁.of_surjective _ hs

end CFSG.Quasithin.LRed5

namespace CFSG.Quasithin
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Timmesfeld.Bridge.eq_one_of_mem_odd_of_mem_two [Finite G] {E P : Subgroup G} (hE : Odd (Nat.card E))
    (hP : IsPGroup 2 P) {x : G} (hxE : x ∈ E) (hxP : x ∈ P) : x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : orderOf x ∣ Nat.card E := Subgroup.orderOf_dvd_natCard E hxE
  have h2 : Odd (orderOf x) := hE.of_dvd_nat h1
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) ⟨x, hxP⟩
  have hk' : orderOf x = 2 ^ k := by rwa [Subgroup.orderOf_mk] at hk
  rw [hk'] at h2
  have hk0 : k = 0 := by
    by_contra hk0
    exact (Nat.not_even_iff_odd.mpr h2) (Nat.even_pow.mpr ⟨even_two, hk0⟩)
  rw [hk0, pow_zero] at hk'
  exact orderOf_eq_one_iff.mp hk'

end CFSG.Quasithin

namespace CFSG.RankThree.PartTwo.Sec11.Item1117Res7Proof
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Sec11.Item1117Res7Proof

namespace CFSG.Sporadic.LySchreier

end CFSG.Sporadic.LySchreier

namespace CFSG.LocalAnalysis.GLTheoremA.H301B

public theorem _root_.CFSG.RankThreeEvenClassification.Helpers.subgroup_map_conj_mul {G : Type*} [Group G] (K : Subgroup G) (a b : G) :
    K.map (MulAut.conj (a * b)).toMonoidHom =
      (K.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

end CFSG.LocalAnalysis.GLTheoremA.H301B

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ggL45E67_center_pow_three (hZ : Nat.card (center G) ∣ 3) {z : G} (hz : z ∈ center G) :
    z ^ 3 = 1 := by
  have h1 : orderOf (⟨z, hz⟩ : center G) ∣ Nat.card (center G) := orderOf_dvd_natCard _
  have h2 : (⟨z, hz⟩ : center G) ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 (h1.trans hZ)
  simpa using congrArg Subtype.val h2

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.Quasithin.H13.L32NSet14

public theorem _root_.CFSG.mem_smul_sylow_iff_inv_mul_mul_mem {X : Type*} [Group X] {p : ℕ} {P : Sylow p X} {g x : X} :
    x ∈ g • P ↔ g⁻¹ * x * g ∈ P := by
  show x ∈ ((g • P : Sylow p X) : Subgroup X) ↔ g⁻¹ * x * g ∈ (P : Subgroup X)
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]

end CFSG.Quasithin.H13.L32NSet14

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public lemma fiveE_conj_inv_of_mul_self_eq_one {G : Type} [Group G] {a x : G}
    (ha : a * a = 1) (hx : x * x = 1) : a * (a * x) * a = (a * x)⁻¹ := by
  have h2 : (a * x)⁻¹ = x * a := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right ha]
  have h1 : a * (a * x) * a = x * a := by
    rw [← mul_assoc a a x, ha, one_mul]
  rw [h1, h2]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.OddStandard.Harada75
open scoped commutatorElement
variable {S : Type} [Group S]

public theorem caseIa_comm_of_eq_one {a b : S} (h : a * b * a⁻¹ * b⁻¹ = 1) : a * b = b * a := by
  have h1 : a * b * a⁻¹ = b := mul_inv_eq_one.mp h
  calc a * b = a * b * a⁻¹ * a := by group
    _ = b * a := by rw [h1]

end CFSG.OddStandard.Harada75

namespace CFSG.LocalAnalysis.GLTheoremA.H301B

end CFSG.LocalAnalysis.GLTheoremA.H301B

namespace CFSG.SignalizerFunctor.Helpers
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem normalizer_inf_of_le (actor first second : Subgroup GroupType)
    (first_normalized : actor ≤ Subgroup.normalizer (first : Set GroupType))
    (second_normalized : actor ≤ Subgroup.normalizer (second : Set GroupType)) :
    actor ≤ Subgroup.normalizer ((first ⊓ second : Subgroup GroupType) : Set GroupType) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro actorElement actor_member element member
  exact ⟨Subgroup.le_normalizer_iff.mp first_normalized actorElement actor_member
    element member.1, Subgroup.le_normalizer_iff.mp second_normalized actorElement
    actor_member element member.2⟩

end CFSG.SignalizerFunctor.Helpers

namespace CFSG.ComponentClassification.RankTwoAltFive
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.CGT.PushingUpLit.T2KSW.WeakCl.lt_inf_normalizer_aux {Q S : Subgroup G} (hS : IsPGroup 2 S) (hQS : Q < S) :
    Q < S ⊓ normalizer (Q : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent S := hS.isNilpotent
  have hlt : Q.subgroupOf S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact hQS.ne (le_antisymm hQS.le (subgroupOf_eq_top.1 h))
  obtain ⟨x, hxN, hxQ⟩ := exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  rw [← subgroupOf_normalizer_eq hQS.le] at hxN
  refine lt_of_le_of_ne (le_inf hQS.le le_normalizer) fun h => hxQ ?_
  have hx : (x : G) ∈ S ⊓ normalizer (Q : Set G) := mem_inf.2 ⟨x.2, hxN⟩
  rw [← h] at hx
  exact hx

end CFSG.ComponentClassification.RankTwoAltFive

namespace CFSG
open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isPGroup_three_zpowers {x : X} (hx3 : x ^ 3 = 1) : IsPGroup 3 (zpowers x) := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hx3) with h | h
  · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h]; rfl)
  · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h]; rfl)

end CFSG

namespace CFSG.KC.LQT.FU
variable {L : List Nat}

public theorem mem_take_getD {j m : Nat} (hj : j < m) (hm : m ≤ L.length) : L.getD j 0 ∈ L.take m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩

end CFSG.KC.LQT.FU

namespace CFSG.RankThree.GF2n.Stroth78.Sec4PSU
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.FourCentralizer.mem_zpowers_iff_of_mul_self_eq_one {w g : G} (hw : w * w = 1) (hw1 : w ≠ 1) :
    g ∈ Subgroup.zpowers w ↔ g = 1 ∨ g = w := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    have hord : orderOf w = 2 := orderOf_eq_prime (by rw [sq, hw]) hw1
    rw [← zpow_mod_orderOf, hord]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left
      rw [Nat.cast_ofNat, h, zpow_zero]
    · right
      rw [Nat.cast_ofNat, h, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

end CFSG.RankThree.GF2n.Stroth78.Sec4PSU

namespace CFSG.LargeExtraspecial.Setting
open Subgroup

public theorem _root_.CFSG.SectionRank.mem_zpowers_iff_eq_or_of_sq {H : Type*} [Group H] {g x : H} (hg : g * g = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      change g ^ (m + m) = 1
      rw [← two_mul, zpow_mul, zpow_two, hg, one_zpow]
    · right
      change g ^ (2 * m + 1) = g
      rw [zpow_add_one, zpow_mul, zpow_two, hg, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

end CFSG.LargeExtraspecial.Setting

namespace CFSG.CGT.Foote82
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.le_normalizer_commutator_of_le_of_le {X A B : Subgroup G}
    (hA : X ≤ Subgroup.normalizer (A : Set G)) (hB : X ≤ Subgroup.normalizer (B : Set G)) :
    X ≤ Subgroup.normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hA hx),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hB hx)]

end CFSG.CGT.Foote82

namespace CFSG.RankThree.PartTwo.Sec21

public theorem _root_.CFSG.card_comap_quot {X : Type} [Group X] [Finite X] (Z : Subgroup X) [Z.Normal]
    (K : Subgroup (X ⧸ Z)) :
    Nat.card (K.comap (QuotientGroup.mk' Z)) = Nat.card K * Nat.card Z := by
  have h1 : (K.comap (QuotientGroup.mk' Z)).index = K.index :=
    Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective Z)
  have h2 := Subgroup.card_mul_index (K.comap (QuotientGroup.mk' Z))
  have h3 := Subgroup.card_mul_index K
  have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [h1] at h2
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h2, h4, ← h3]
  ring

end CFSG.RankThree.PartTwo.Sec21

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.RankThree.GF2n
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {t : G}

omit [Finite G] in
public theorem _root_.CFSG.ggConj_mem_zpowers_of_commute {t c h : G} (hc : c * t = t * c)
    (hh : h ∈ Subgroup.zpowers t) : c * h * c⁻¹ ∈ Subgroup.zpowers t := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  have hck : c * t ^ k = t ^ k * c := Commute.zpow_right (show Commute c t from hc) k
  have e : c * t ^ k * c⁻¹ = t ^ k := by rw [hck]; group
  rw [e]
  exact Subgroup.zpow_mem_zpowers t k

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG

public theorem sec12J_card_inf_ker_mul {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (H : Subgroup G) : Nat.card (H ⊓ f.ker : Subgroup G) * Nat.card (H.map f) = Nat.card H := by
  have h := Subgroup.card_ker_mul_card_range (f.domRestrict H)
  rw [MonoidHom.ker_domRestrict, MonoidHom.domRestrict_range,
    ← Subgroup.inf_subgroupOf_left] at h
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ f.ker ≤ H)).toEquiv]
  exact h

end CFSG

namespace CFSG.AGLEmbeddingD2.GN
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.AGLEmbeddingD2.GN

namespace CFSG.CGT.Foote82

public theorem _root_.CFSG.card_sup_le_mul_of_le_normalizer {M : Type*} [Group M] [Finite M] {H N : Subgroup M}
    (h : H ≤ Subgroup.normalizer (N : Set M)) :
    Nat.card ↥(H ⊔ N) ≤ Nat.card H * Nat.card N := by
  have hsurj : Function.Surjective (fun x : H × N =>
      (⟨x.1 * x.2, Subgroup.mul_mem _ (Subgroup.mem_sup_left x.1.2)
        (Subgroup.mem_sup_right x.2.2)⟩ : ↥(H ⊔ N))) := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ ((H ⊔ N : Subgroup M) : Set M) := hz
    rw [Subgroup.coe_mul_of_left_le_normalizer_right H N h] at hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := hz'
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  calc Nat.card ↥(H ⊔ N) ≤ Nat.card (H × N) := Nat.card_le_card_of_surjective _ hsurj
    _ = Nat.card H * Nat.card N := Nat.card_prod _ _

end CFSG.CGT.Foote82

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F.A5Four
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem _root_.CFSG.pow_three_of_orderOf_three {ω : Fˣ} (hω : orderOf ω = 3) : ω ^ 3 = 1 := by
  rw [← hω]
  exact pow_orderOf_eq_one ω

end CFSG.LocalAnalysis.GLTheoremA.Y10F.A5Four

namespace CFSG.LocalAnalysis.Gross82.FieldOrder

public theorem _root_.CFSG.pow_three_mod_three (x : ℕ) : x ^ 3 % 3 = x % 3 := by
  have h : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases hx : x % 3 <;> simp [Nat.pow_mod, hx]

end CFSG.LocalAnalysis.Gross82.FieldOrder

namespace CFSG.QuasithinUnique.Setup.X6

public theorem map_isSolvable_equiv {S S' : Type*} [Group S] [Group S'] (e : S ≃* S') (M : Subgroup S)
    (hs : Group.IsSolvable ↥M) : Group.IsSolvable ↥(M.map e.toMonoidHom) :=
  Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.equivMapOfInjective M e.toMonoidHom e.injective).symm.toMonoidHom)
    (Subgroup.equivMapOfInjective M e.toMonoidHom e.injective).symm.injective

end CFSG.QuasithinUnique.Setup.X6

namespace CFSG.LocalAnalysis.WeakClosure81
variable {F : Type} [Field F] {m : ℕ}

public lemma suConfRad_neg_eq [CharP F 2] (x : Fin m → F) : -x = x := by
  funext i
  exact CharTwo.neg_eq (x i)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG
variable {K : Type} [Field K] {m : ℕ}

public theorem lagVec_add_self [CharP K 2] (v : Fin m → K) : v + v = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

end CFSG

namespace CFSG

public theorem sec46_card_comap {S : Type} [Group S] [Finite S] (E : Subgroup S) [E.Normal]
    (C : Subgroup (S ⧸ E)) :
    Nat.card (C.comap (QuotientGroup.mk' E)) = Nat.card E * Nat.card C := by
  have h1 : (C.comap (QuotientGroup.mk' E)).index = C.index :=
    Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective E)
  have hpos : 0 < C.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have key : Nat.card (C.comap (QuotientGroup.mk' E)) * C.index =
      (Nat.card E * Nat.card C) * C.index := by
    calc Nat.card (C.comap (QuotientGroup.mk' E)) * C.index
        = Nat.card (C.comap (QuotientGroup.mk' E)) * (C.comap (QuotientGroup.mk' E)).index := by
          rw [h1]
      _ = Nat.card S := Subgroup.card_mul_index (C.comap (QuotientGroup.mk' E))
      _ = Nat.card E * E.index := (Subgroup.card_mul_index E).symm
      _ = Nat.card E * Nat.card (S ⧸ E) := by rw [Subgroup.index_eq_card]
      _ = Nat.card E * (Nat.card C * C.index) := by rw [← Subgroup.card_mul_index C]
      _ = (Nat.card E * Nat.card C) * C.index := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos key

end CFSG

namespace CFSG

public lemma cover_cube_center {L : Type*} [Group L]
    (hZ : Nat.card (Subgroup.center L) = 3) {y : L} (hy : y ∈ Subgroup.center L) :
    y ^ 3 = 1 := by
  have h := pow_card_eq_one' (G := ↥(Subgroup.center L)) (x := ⟨y, hy⟩)
  rw [hZ] at h
  simpa using congrArg Subtype.val h

end CFSG

namespace CFSG
open scoped IsMulCommutative commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

public theorem relIndex_sup_eq_relIndex_inf_of_normalizes {H K : Subgroup G} (hK : H ≤ Subgroup.normalizer (K : Set G)) :
    H.relIndex (H ⊔ K) = (H ⊓ K).relIndex K := by
  have hKrel : K.relIndex (H ⊔ K) = K.relIndex H := by
    have := Subgroup.normal_subgroupOf_of_le_normalizer hK
    have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hK
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient H K hK).toEquiv.symm
  have hmul : (H ⊓ K).relIndex H * H.relIndex (H ⊔ K) =
      (H ⊓ K).relIndex K * (H ⊓ K).relIndex H := by
    calc (H ⊓ K).relIndex H * H.relIndex (H ⊔ K) = (H ⊓ K).relIndex (H ⊔ K) :=
          Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left le_sup_left
      _ = (H ⊓ K).relIndex K * K.relIndex (H ⊔ K) :=
          (Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le_sup_right).symm
      _ = (H ⊓ K).relIndex K * (H ⊓ K).relIndex H := by
          rw [hKrel, Subgroup.inf_relIndex_left]
  have hpos : 0 < (H ⊓ K).relIndex H :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (H ⊓ K).subgroupOf H))
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul, mul_comm])

end CFSG

namespace CFSG.EvenSporadicStandard.Finkelstein77.Lemma25Proof
open Subgroup
variable {G : Type*} [Group G]

end CFSG.EvenSporadicStandard.Finkelstein77.Lemma25Proof

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.St84.Setup.exists_pow_two_of_mem {T : Subgroup G} (hT : IsPGroup 2 T) {t : G} (ht : t ∈ T) :
    ∃ n : ℕ, t ^ 2 ^ n = 1 := by
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG

namespace CFSG.AGLEmbeddingD2
open scoped commutatorElement IsMulCommutative
open Subgroup

public theorem mem_zpowers_of_coe_mem_zpowers {G : Type*} [Group G] {A : Subgroup G} {ζ y : A}
    (h : (y : G) ∈ zpowers (ζ : G)) : y ∈ zpowers ζ := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext (by simpa using hn)⟩

end CFSG.AGLEmbeddingD2

namespace CFSG.RankThree.PartTwo.Sec14.Proof1413Res3
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.eq_one_of_mem_pgroup_odd {H : Type*} [Group H] {P K : Subgroup H} (hP : IsPGroup 2 P)
    (hK : ¬ 2 ∣ Nat.card K) {x : H} (hxP : x ∈ P) (hxK : x ∈ K) : x = 1 := by
  obtain ⟨k, hk⟩ := hP ⟨x, hxP⟩
  have h1 : orderOf x ∣ 2 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    have := congrArg Subtype.val hk
    simpa using this
  have h2 : orderOf x ∣ Nat.card K := by
    rw [show orderOf x = orderOf (⟨x, hxK⟩ : K) from Subgroup.orderOf_coe ⟨x, hxK⟩]
    exact orderOf_dvd_natCard _
  have hcop : Nat.Coprime (2 ^ k) (Nat.card K) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hK)
  have h3 : orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

end CFSG.RankThree.PartTwo.Sec14.Proof1413Res3

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem fail614_lt_inf_normalizer {p : ℕ} [Fact p.Prime] {Y V : Subgroup G}
    (hV : IsPGroup p V) (hYV : Y < V) : Y < V ⊓ Subgroup.normalizer (Y : Set G) := by
  have hnil : Group.IsNilpotent V := hV.isNilpotent
  have hlt : Y.subgroupOf V < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hYV.ne
    apply le_antisymm hYV.le
    intro x hx
    have : (⟨x, hx⟩ : V) ∈ Y.subgroupOf V := htop ▸ Subgroup.mem_top _
    exact this
  have hnorm := Group.normalizerCondition_of_isNilpotent (G := V) _ hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hYV.le] at hnorm
  obtain ⟨⟨n, hnV⟩, hnN, hnY⟩ := exists_mem_notMem_of_lt hnorm
  refine lt_of_le_of_ne (le_inf hYV.le Subgroup.le_normalizer) fun h => hnY ?_
  have : n ∈ V ⊓ Subgroup.normalizer (Y : Set G) := ⟨hnV, hnN⟩
  rw [← h] at this
  exact this

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.FF81.Lift
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.exists_odd_pow_isPGroup_two (g : G) : ∃ m : ℕ, Odd m ∧ IsPGroup 2 (Subgroup.zpowers (g ^ m)) := by
  obtain ⟨e, u, hu, hge⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  refine ⟨u, hu, fun x => ⟨e, ?_⟩⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.2
  apply Subtype.ext
  have h1 : (g ^ u) ^ (2 ^ e) = 1 := by
    rw [← pow_mul, mul_comm, ← hge, pow_orderOf_eq_one]
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← hz, ← zpow_natCast, ← zpow_mul, mul_comm z, zpow_mul,
    zpow_natCast, h1, one_zpow]

end CFSG.RankThree.PartTwo.Sec21.FF81.Lift

namespace CFSG

end CFSG

namespace CFSG.CGT.Foote82.CaseIPerm
open Equiv
open Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

end CFSG.CGT.Foote82.CaseIPerm

namespace CFSG

public theorem card_map_mulAutConj {X : Type} [Group X] (P : Subgroup X) (d : X) :
    Nat.card (P.map (MulAut.conj d).toMonoidHom) = Nat.card P :=
  Subgroup.card_map_of_injective (MulAut.conj d).injective

end CFSG

namespace CFSG.AGLEmbedding.AlternatingFour

end CFSG.AGLEmbedding.AlternatingFour

namespace CFSG.ComponentClassification.OddCore

public theorem _root_.CFSG.GH74.GLS.SP.Local.zstar_odd_card_sup {G : Type*} [Group G] (left right : Subgroup G) [left.Normal]
    (hleft : Odd (Nat.card left)) (hright : Odd (Nat.card right)) :
    Odd (Nat.card (left ⊔ right : Subgroup G)) := by
  have hindex : Odd (left.relIndex right) :=
    hright.of_dvd_nat (left.relIndex_dvd_card right)
  have hcard : Nat.card left * left.relIndex (left ⊔ right) =
      Nat.card (left ⊔ right : Subgroup G) := by
    have hmul := (left.subgroupOf (left ⊔ right)).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv] at hmul
    exact hmul
  rw [Subgroup.relIndex_sup_left right left] at hcard
  rw [← hcard]
  exact hleft.mul hindex

end CFSG.ComponentClassification.OddCore

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.B1Red.isSolvable_sup_of_isSolvable_of_le_normalizer {M N : Subgroup G}
    (hN : N ≤ Subgroup.normalizer (M : Set G)) [Group.IsSolvable M] [Group.IsSolvable N] :
    Group.IsSolvable ↥(M ⊔ N) := by
  have hML : M ≤ M ⊔ N := le_sup_left
  have hNL : N ≤ M ⊔ N := le_sup_right
  have hLnorm : M ⊔ N ≤ Subgroup.normalizer (M : Set G) := sup_le Subgroup.le_normalizer hN
  have hnormal : (M.subgroupOf (M ⊔ N)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hML).mpr hLnorm
  have hMsolv : Group.IsSolvable ↥(M.subgroupOf (M ⊔ N)) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hML).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hML).injective
  let f : ↥N →* ↥(M ⊔ N) ⧸ M.subgroupOf (M ⊔ N) :=
    (QuotientGroup.mk' (M.subgroupOf (M ⊔ N))).comp (Subgroup.inclusion hNL)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf (M ⊔ N)) y
    have hx' : x ∈ (↑(M ⊔ N) : Set G) := hx
    rw [Subgroup.coe_mul_of_right_le_normalizer_left M N hN] at hx'
    obtain ⟨m, hm, n, hn, rfl⟩ := hx'
    refine ⟨⟨n, hn⟩, ?_⟩
    simp only [f, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hn' : n ∈ Subgroup.normalizer (M : Set G) := hN hn
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hn') m).mp hm
    simpa [mul_assoc] using this
  have : Group.IsSolvable (↥(M ⊔ N) ⧸ M.subgroupOf (M ⊔ N)) :=
    Group.isSolvable_of_surjective hf
  exact Group.isSolvable_of_subgroup_quotient (M.subgroupOf (M ⊔ N))

end CFSG.Quasithin

namespace CFSG
variable {G : Type} [Group G] [Finite G]

public theorem res1340_le_of_inf_normalizer_le {p : ℕ} [Fact p.Prime] {R Z : Subgroup G}
    (hR : IsPGroup p R) (hZ : IsPGroup p Z) (hRZ : R ≤ Subgroup.normalizer (Z : Set G))
    (h : Z ⊓ Subgroup.normalizer (R : Set G) ≤ R) : Z ≤ R := by
  have hHp : IsPGroup p ↥(R ⊔ Z) := IsPGroup.to_sup_of_normal_right' hR hZ hRZ
  have : Group.IsNilpotent ↥(R ⊔ Z) := hHp.isNilpotent
  have hself : Subgroup.normalizer ((R.subgroupOf (R ⊔ Z) : Subgroup ↥(R ⊔ Z)) : Set ↥(R ⊔ Z)) =
      R.subgroupOf (R ⊔ Z) := by
    refine le_antisymm (fun x hx => ?_) Subgroup.le_normalizer
    rw [← Subgroup.subgroupOf_normalizer_eq le_sup_left, Subgroup.mem_subgroupOf] at hx
    have hx' : (x : G) ∈ ((R ⊔ Z : Subgroup G) : Set G) := x.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right R Z hRZ] at hx'
    obtain ⟨r, hr, w, hw, hrw⟩ := hx'
    have hwN : w ∈ Subgroup.normalizer (R : Set G) := by
      have e : w = r⁻¹ * x := by rw [← hrw, inv_mul_cancel_left]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.le_normalizer (R.inv_mem hr)) hx
    rw [Subgroup.mem_subgroupOf, ← hrw]
    exact R.mul_mem hr (h ⟨hw, hwN⟩)
  have htop := normalizerCondition_iff_only_full_group_self_normalizing.mp
    Group.normalizerCondition_of_isNilpotent _ hself
  intro w hw
  have hmem : (⟨w, Subgroup.mem_sup_right hw⟩ : ↥(R ⊔ Z)) ∈ R.subgroupOf (R ⊔ Z) := by
    rw [htop]
    exact Subgroup.mem_top _
  exact hmem

end CFSG

namespace CFSG.StandardType
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.kx_exists_mem_normalizer_not_mem_of_lt {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    (hQ : IsPGroup p Q) (hPQ : P < Q) :
    ∃ q ∈ Q, q ∈ Subgroup.normalizer (P : Set G) ∧ q ∉ P := by
  have : Group.IsNilpotent ↥Q := hQ.isNilpotent
  have hlt : P.subgroupOf Q < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact hPQ.not_ge fun q hq => (Subgroup.subgroupOf_eq_top.mp h) hq
  obtain ⟨q, hqN, hqP⟩ := exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  refine ⟨q, q.2, ?_, hqP⟩
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · intro hk
    have := (Subgroup.mem_normalizer_iff.mp hqN ⟨k, hPQ.le hk⟩).mp hk
    exact this
  · intro hk
    have hkQ : k ∈ Q := by
      have := Q.mul_mem (Q.mul_mem (Q.inv_mem q.2) (hPQ.le hk)) q.2
      simpa [mul_assoc] using this
    exact (Subgroup.mem_normalizer_iff.mp hqN ⟨k, hkQ⟩).mpr hk

end CFSG.StandardType

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

public theorem _root_.CFSG.ASVolI.burnsideC4h_le_pCore_two {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    (h : IsPGroup 2 N) : N ≤ CFSG.pCore 2 G := by
  rw [CFSG.pCore_eq_iSup]
  exact le_iSup_of_le N (le_iSup_of_le hN (le_iSup_of_le h le_rfl))

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.LinearAlgebra.RootGroupSL
open scoped commutatorElement

end CFSG.LinearAlgebra.RootGroupSL

namespace CFSG.QuasithinUnique.Lin2

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.ff_odd_card_of_forall_odd_order {G : Type} [Group G] [Finite G]
    (h : ∀ x : G, Odd (orderOf x)) : Odd (Nat.card G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.mp hev)
  have h1 := h z
  rw [hz] at h1
  exact absurd h1 (by decide)

end CFSG.QuasithinUnique.Lin2

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem class_two_pow_aux (x y : G) (_hx : Commute ⁅y, x⁆ x) (hy : Commute ⁅y, x⁆ y)
    (n : ℕ) : y ^ n * x = ⁅y, x⁆ ^ n * (x * y ^ n) := by
  have hc : y * x = ⁅y, x⁆ * (x * y) := by
    rw [commutatorElement_def]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : y * ⁅y, x⁆ ^ n = ⁅y, x⁆ ^ n * y := (hy.symm.pow_right n).eq
    calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
      _ = y * (⁅y, x⁆ ^ n * (x * y ^ n)) := by rw [ih]
      _ = ⁅y, x⁆ ^ n * (y * x) * y ^ n := by rw [← mul_assoc, h1]; group
      _ = ⁅y, x⁆ ^ n * (⁅y, x⁆ * (x * y)) * y ^ n := by rw [hc]
      _ = ⁅y, x⁆ ^ (n + 1) * (x * y ^ (n + 1)) := by rw [pow_succ, pow_succ']; group

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree

namespace CFSG.ComponentClassification.GSThmB.A10T
open Subgroup

public theorem exists_involution_inf_center {B : Type*} [Group B] [Finite B]
    (hB : IsPGroup 2 B) {N : Subgroup B} [N.Normal] (hN : N ≠ ⊥) :
    ∃ b ∈ N, b ∈ center B ∧ orderOf b = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent B := hB.isNilpotent
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hN
  rcases (hB.to_subgroup (N ⊓ center B)).card_eq_or_dvd with h | h
  · exact absurd (eq_bot_of_card_eq _ h) hne
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h
    exact ⟨x, (mem_inf.mp x.2).1, (mem_inf.mp x.2).2, by rw [orderOf_coe, hx]⟩

end CFSG.ComponentClassification.GSThmB.A10T

namespace CFSG.LocalAnalysis.EvenBN.Tits.Thm49E
variable {G : Type} [Group G]

public theorem _root_.CFSG.threeComm_conj_comm (v : G) {a b : G} (h : a * b = b * a) :
    v * a * v⁻¹ * (v * b * v⁻¹) = v * b * v⁻¹ * (v * a * v⁻¹) := by
  calc v * a * v⁻¹ * (v * b * v⁻¹) = v * (a * b) * v⁻¹ := by group
    _ = v * (b * a) * v⁻¹ := by rw [h]
    _ = v * b * v⁻¹ * (v * a * v⁻¹) := by group

end CFSG.LocalAnalysis.EvenBN.Tits.Thm49E

namespace CFSG

public theorem mem_planes {i j : Fin 2} (hij : i ≠ j) (m : Fin 2) : m = i ∨ m = j := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all

end CFSG

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ParrottLeviExc.TwE6.PB1

public theorem _root_.CFSG.card_range_eq_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) : Nat.card ↥f.range = Nat.card G :=
  (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ParrottLeviExc.TwE6.PB1

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

public theorem cpl_natCard_ne_zero {α : Type*} [Zero α] [Finite α] :
    Nat.card {x : α // x ≠ 0} + 1 = Nat.card α := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card α := Fintype.card_pos
  omega

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.OddStandard.SmallF3.Omega
open scoped commutatorElement
variable {G : Type} [Group G]

public lemma _root_.CFSG.tim77_commutator_mul_right {a b c : G}
    (h : b * ⁅a, c⁆ = ⁅a, c⁆ * b) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj a b c]
  have e : ⁅a, b⁆ * b * ⁅a, c⁆ * b⁻¹ = ⁅a, b⁆ * (b * ⁅a, c⁆) * b⁻¹ := by group
  rw [e, h]
  group

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.StandardRecognition
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.y7c_commutator_mul_of_central {v a w b : G} (hva : Commute v a)
    (hvw : Commute v w) (hvb : Commute v b) (hwa : Commute w a) (hwb : Commute w b) :
    ⁅v * a, w * b⁆ = ⁅a, b⁆ := by
  have hv : Commute v (a * w * b * a⁻¹) :=
    ((hva.mul_right hvw).mul_right hvb).mul_right hva.inv_right
  have hw : Commute w (a * b * a⁻¹ * b⁻¹) :=
    ((hwa.mul_right hwb).mul_right hwa.inv_right).mul_right hwb.inv_right
  rw [commutatorElement_def, commutatorElement_def]
  calc v * a * (w * b) * (v * a)⁻¹ * (w * b)⁻¹
      = v * (a * w * b * a⁻¹) * v⁻¹ * (b⁻¹ * w⁻¹) := by group
    _ = a * w * b * a⁻¹ * v * v⁻¹ * (b⁻¹ * w⁻¹) := by rw [hv.eq]
    _ = a * w * b * a⁻¹ * b⁻¹ * w⁻¹ := by group
    _ = w * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by rw [← hwa.eq]; group
    _ = a * b * a⁻¹ * b⁻¹ * w * w⁻¹ := by rw [hw.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end CFSG.ComponentClassification.StandardRecognition

namespace CFSG.Semidihedral.Principal.CyclicInversion
open scoped BigOperators Classical
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.le_centralizer_self_of_cyclic (W : Subgroup G) [IsCyclic W] :
    W ≤ Subgroup.centralizer (W : Set G) := by
  let : CommGroup W := IsCyclic.commGroup
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : W) ⟨x, hx⟩)

end CFSG.Semidihedral.Principal.CyclicInversion

namespace CFSG
open scoped commutatorElement
variable {G : Type*} [Group G] (K : Subgroup G)

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.HaradaModel
open Subgroup
variable {G : Type} [Group G]

public lemma mem_centralizer_conj_singleton_iff {c x w : G} :
    w ∈ centralizer ({c * x * c⁻¹} : Set G) ↔ c⁻¹ * w * c ∈ centralizer ({x} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc c⁻¹ * w * c * x = c⁻¹ * (w * (c * x * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * x * c⁻¹) * w) * c := by rw [h]
      _ = x * (c⁻¹ * w * c) := by group
  · intro h
    calc w * (c * x * c⁻¹) = c * (c⁻¹ * w * c * x) * c⁻¹ := by group
      _ = c * (x * (c⁻¹ * w * c)) * c⁻¹ := by rw [h]
      _ = (c * x * c⁻¹) * w := by group

end CFSG.EvenSporadicStandard.HNRecog.HaradaModel

namespace CFSG.RankThree.GF2n.Parrott

public theorem _root_.CFSG.zjr_mem_normalizer_center {G : Type*} [Group G] {X : Subgroup G} {b : G}
    (hb : b ∈ Subgroup.normalizer (X : Set G)) :
    b ∈ Subgroup.normalizer ((X ⊓ Subgroup.centralizer (X : Set G) : Subgroup G) : Set G) := by
  have key : ∀ {b : G}, b ∈ Subgroup.normalizer (X : Set G) →
      ∀ z ∈ X ⊓ Subgroup.centralizer (X : Set G),
        b * z * b⁻¹ ∈ X ⊓ Subgroup.centralizer (X : Set G) := by
    intro b hb z hz
    obtain ⟨hzX, hzC⟩ := Subgroup.mem_inf.mp hz
    refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_normalizer_iff.mp hb z).mp hzX, ?_⟩
    rw [Subgroup.mem_centralizer_iff] at hzC ⊢
    intro y hy
    have hy' : b⁻¹ * y * b ∈ X := by
      have := (Subgroup.mem_normalizer_iff.mp (inv_mem hb) y).mp hy
      simpa using this
    have h1 := hzC _ hy'
    calc y * (b * z * b⁻¹) = b * ((b⁻¹ * y * b) * z) * b⁻¹ := by group
      _ = b * (z * (b⁻¹ * y * b)) * b⁻¹ := by rw [h1]
      _ = b * z * b⁻¹ * y := by group
  rw [Subgroup.mem_normalizer_iff]
  intro z
  refine ⟨key hb z, fun hz => ?_⟩
  have h := key (inv_mem hb) _ hz
  convert h using 1
  group

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointP
open Subgroup
open CFSG.LocalAnalysis.RankFourTheoremC
open scoped commutatorElement Pointwise

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.normal_centralizer_of_normal' {X : Type*} [Group X] {K : Subgroup X}
    (hK : K.Normal) : (centralizer (K : Set X)).Normal :=
  ⟨fun c hc y => by
    rw [mem_centralizer_iff]
    intro k hk
    have h1 : (y⁻¹ * k * y) * c = c * (y⁻¹ * k * y) :=
      mem_centralizer_iff.mp hc (y⁻¹ * k * y) (by simpa using hK.conj_mem k hk y⁻¹)
    calc k * (y * c * y⁻¹) = y * ((y⁻¹ * k * y) * c) * y⁻¹ := by group
      _ = y * (c * (y⁻¹ * k * y)) * y⁻¹ := by rw [h1]
      _ = y * c * y⁻¹ * k := by group⟩

end CFSG.LocalAnalysis.RankFourTheoremC.PPointP

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.cbs_card_sup_of_inf_eq_bot {K U : Subgroup W} (h : K ⊓ U = ⊥) :
    Nat.card (K ⊔ U : Subgroup W) = Nat.card K * Nat.card U := by
  have hmem : ∀ z : K × U, (z.1 : W) * z.2 ∈ K ⊔ U := fun z =>
    (K ⊔ U).mul_mem (mem_sup_left z.1.2) (mem_sup_right z.2.2)
  let f : K × U → (K ⊔ U : Subgroup W) := fun z => ⟨(z.1 : W) * z.2, hmem z⟩
  have hinj : Function.Injective f := by
    rintro ⟨k, u⟩ ⟨k', u'⟩ hku
    have h' : (k : W) * u = k' * u' := congrArg Subtype.val hku
    have hk : (k' : W)⁻¹ * k ∈ K ⊓ U := by
      refine ⟨K.mul_mem (K.inv_mem k'.2) k.2, ?_⟩
      have e : (k' : W)⁻¹ * k = u' * (u : W)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h', mul_inv_cancel_right]
      rw [e]
      exact U.mul_mem u'.2 (U.inv_mem u.2)
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at hk
    have hkk : k = k' := Subtype.ext hk.symm
    subst hkk
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen

namespace CFSG.RankThree.PartTwo.Sec8.Hering611

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49.zpowers_eq_triple {H : Type} [Group H] {g x : H} (hord : orderOf g = 3)
    (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g ∨ x = g ^ 2 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h : g ^ (k % 3) = g ^ k := by
    have h0 := zpow_mod_orderOf g k
    rw [hord] at h0
    simpa using h0
  rw [← h]
  have hm0 : 0 ≤ k % 3 := by omega
  have hm3 : k % 3 < 3 := by omega
  generalize k % 3 = m at hm0 hm3 ⊢
  interval_cases m <;> simp

end CFSG.RankThree.PartTwo.Sec8.Hering611

namespace CFSG.OddStandard.SmallF3.Omega

public lemma _root_.CFSG.Monster.Existence.eb_conj_sq {G : Type*} [Group G] {t g : G} (ht : t * t = 1) :
    (g * t * g⁻¹) * (g * t * g⁻¹) = 1 := by
  rw [show g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ by group, ht, mul_one,
    mul_inv_cancel]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.QuasithinUnique.Setup
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.QuasithinUnique.Setup

namespace CFSG

public theorem sq_of_order_two {M : Type*} [Monoid M] {x : M} (h : orderOf x = 2) : x * x = 1 := by
  rw [← sq, ← h]
  exact pow_orderOf_eq_one x

end CFSG

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmEW.Ae5Q8

public theorem _root_.CFSG.eq_one_of_odd_orderOf_of_mul_self {G : Type*} [Group G] {x : G} (h2 : x * x = 1)
    (hodd : Odd (orderOf x)) : x = 1 := by
  have h6 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp h6 with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at hodd
    exact absurd hodd (by decide)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThmEW.Ae5Q8

namespace CFSG
variable {G : Type*} [Group G]

public theorem le_zpowers_of_isCyclic [Finite G] {p : ℕ} (hp : p.Prime) {K : Subgroup G}
    (hK : IsCyclic K) (hKp : ∀ c ∈ K, c ^ p = 1) {x : G} (hxK : x ∈ K) (hx1 : x ≠ 1) :
    K ≤ Subgroup.zpowers x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := hK.exists_generator
  have horder_g : orderOf g = Nat.card K := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := by
    apply Subtype.ext
    simpa using hKp (g : G) g.2
  have hcardK_dvd : Nat.card K ∣ p := horder_g ▸ orderOf_dvd_of_pow_eq_one hgp
  have hcardK_le : Nat.card K ≤ p := Nat.le_of_dvd hp.pos hcardK_dvd
  have horder_x : orderOf x = p := orderOf_eq_prime (hKp x hxK) hx1
  have hzx : Subgroup.zpowers x ≤ K := Subgroup.zpowers_le.mpr hxK
  have hcard_le : Nat.card K ≤ Nat.card (Subgroup.zpowers x) := by
    rw [Nat.card_zpowers, horder_x]
    exact hcardK_le
  have heq : Subgroup.zpowers x = K := Subgroup.eq_of_le_of_card_ge hzx hcard_le
  exact heq.ge

end CFSG

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

public theorem mul_self_map_conj {X : Subgroup G} (hX : ∀ x ∈ X, x * x = 1) (g : G) :
    ∀ x ∈ X.map (MulAut.conj g).toMonoidHom, x * x = 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_mul, hX x hx, map_one]

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG.Sporadic.Co1I301

public theorem _root_.CFSG.exists_normalizing_of_not_le {G : Type*} [Group G] [Finite G]
    {Q R' : Subgroup G} (hR : IsPGroup 2 R') (hRR : Q ≤ R') (hne : ¬ R' ≤ Q) :
    ∃ y ∈ R', y ∈ Subgroup.normalizer (Q : Set G) ∧ y ∉ Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hR.isNilpotent
  set Q' : Subgroup R' := Q.subgroupOf R'
  have hlt : Q' < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hne fun r hr => ?_
    have h1 : (⟨r, hr⟩ : R') ∈ Q' := htop ▸ Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.1 h1
  obtain ⟨y, hyN, hyQ⟩ := _root_.exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent Q' hlt)
  have hconj : ∀ u : R', u ∈ Subgroup.normalizer (Q' : Set R') → ∀ q ∈ Q,
      (u : G) * q * (u : G)⁻¹ ∈ Q := by
    intro u hu q hq
    have h1 := (Subgroup.mem_normalizer_iff.1 hu ⟨q, hRR hq⟩).1 (Subgroup.mem_subgroupOf.2 hq)
    have h2 := Subgroup.mem_subgroupOf.1 h1
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at h2
  have hN : (y : G) ∈ Subgroup.normalizer (Q : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro q
    refine ⟨hconj y hyN q, fun hq => ?_⟩
    have h := hconj y⁻¹ ((Subgroup.normalizer (Q' : Set R')).inv_mem hyN) _ hq
    rw [Subgroup.coe_inv, inv_inv] at h
    have e : (y : G)⁻¹ * ((y : G) * q * (y : G)⁻¹) * (y : G) = q := by group
    rwa [e] at h
  exact ⟨y, y.2, hN, fun h => hyQ (Subgroup.mem_subgroupOf.2 h)⟩

end CFSG.Sporadic.Co1I301

namespace CFSG.RankThree.PartTwo.Sec4.Step462UAlphaProof

end CFSG.RankThree.PartTwo.Sec4.Step462UAlphaProof

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public lemma _root_.CFSG.fi24in_relIndex_ne_zero [Finite G] {H R : Subgroup G} :
    H.relIndex R ≠ 0 := by
  rw [Subgroup.relIndex]
  exact Subgroup.index_ne_zero_of_finite

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.S152Y

public theorem _root_.CFSG.ClassicalInvolution.mul_self_eq_one_of_natCard_eq_two {B : Type*} [Group B] {X : Subgroup B} (hX : Nat.card X = 2) :
    ∀ x ∈ X, x * x = 1 := by
  intro x hx
  have : (⟨x, hx⟩ : X) ^ Nat.card X = 1 := pow_card_eq_one'
  rw [hX] at this
  have h2 : x ^ 2 = 1 := by simpa using congrArg Subtype.val this
  rwa [pow_two] at h2

end CFSG.Quasithin.S152Y

namespace CFSG.ClassicalGroups.Unitary
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
public theorem card_units_of_card (hK : Nat.card K = (p ^ f) ^ 2) :
    Nat.card Kˣ = (p ^ f) ^ 2 - 1 := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]

end CFSG.ClassicalGroups.Unitary

namespace CFSG.Quasithin.H13.U3.GC137

public theorem _root_.CFSG.RankThreeEvenClassification.Helpers.card_map_mul_card_kernel_of_kernel_le {G H : Type*} [Group G] [Group H] (f : G →* H) (A : Subgroup G)
    (h : f.ker ≤ A) : Nat.card (A.map f) * Nat.card f.ker = Nat.card A := by
  have h1 := Subgroup.card_ker_mul_card_range (f.domRestrict A)
  rw [MonoidHom.ker_domRestrict, MonoidHom.domRestrict_range] at h1
  have h2 : Nat.card ↥(f.ker.subgroupOf A) = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
  rw [h2, mul_comm] at h1
  exact h1

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.GF2Type.Smith1980Orth

public theorem eq_one_of_pow_two_of_pow_three {M : Type*} [Group M] {x : M} (h2 : x ^ 2 = 1)
    (h3 : x ^ 3 = 1) : x = 1 := by
  calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
    _ = 1 := by rw [h3, h2, inv_one, mul_one]

end CFSG.GF2Type.Smith1980Orth

namespace CFSG.Quasithin.L34Amalgam

public theorem _root_.CFSG.Timmesfeld.Bridge.OddTransp.mem_conj_sylow_iff {G : Type*} [Group G] {p : ℕ} {P : Sylow p G} {g x : G} :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]

end CFSG.Quasithin.L34Amalgam

namespace CFSG

public theorem isPGroup_of_pow {X : Type*} [Group X] {E : Subgroup X}
    (h : ∀ x ∈ E, x ^ 3 = 1) : IsPGroup 3 E := fun x =>
  ⟨1, by rw [pow_one]; exact Subtype.ext (by simpa using h x x.2)⟩

end CFSG

namespace CFSG

public theorem eq_one_of_pow_three_pow_two {A : Type*} [Group A] {x : A} {k : ℕ} (h3 : x ^ 3 = 1)
    (h2 : x ^ 2 ^ k = 1) : x = 1 := by
  have d3 := orderOf_dvd_of_pow_eq_one h3
  have d2 := orderOf_dvd_of_pow_eq_one h2
  have hg : orderOf x ∣ Nat.gcd 3 (2 ^ k) := Nat.dvd_gcd d3 d2
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right k (by decide))] at hg
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg)

end CFSG

namespace CFSG

public lemma zpow_parity {H : Type} [Group H] (g : H) (hg : g * g = 1) (k : ℤ) :
    g ^ k = 1 ∨ g ^ k = g := by
  have hs2' : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, hs2', one_zpow]
  · right
    rw [zpow_add, zpow_mul, hs2', one_zpow, one_mul, zpow_one]

end CFSG

namespace CFSG.StandardType

public theorem ggSL9_pow_val_add {M : Type*} [Monoid M] {x : M} (hx : x ^ 7 = 1)
    (a b : ZMod 7) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hx]

end CFSG.StandardType

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K105
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem _root_.CFSG.three_eq_one_of_charTwo : (3 : K) = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : (3 : K) = 2 + 1 := by norm_num
  rw [h3, h2, zero_add]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K105

namespace CFSG.OddStandard.HigherRank.YamadaG23

public theorem isSolvable_sup_of_normal_solvable {X : Type*} [Group X]
    (N₁ N₂ : Subgroup X) [hN₁ : N₁.Normal] [Group.IsSolvable ↥N₁] [Group.IsSolvable ↥N₂] :
    Group.IsSolvable ↥(N₁ ⊔ N₂) := by
  let L : Subgroup X := N₁ ⊔ N₂
  let M : Subgroup ↥L := N₁.subgroupOf L
  have hM : M.Normal := Subgroup.normal_subgroupOf
  have hMsolv : Group.IsSolvable M :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_sup_left : N₁ ≤ L)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe le_sup_left).injective
  let f : ↥N₂ →* ↥L ⧸ M :=
    (QuotientGroup.mk' M).comp (Subgroup.inclusion (le_sup_right : N₂ ≤ L))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_normal_left (s := N₁) (t := N₂)).mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [f, MonoidHom.comp_apply]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using hN₁.conj_mem' a ha b
  have : Group.IsSolvable (↥L ⧸ M) := Group.isSolvable_of_surjective hf
  exact Group.isSolvable_of_subgroup_quotient M

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.Quasithin.F112Crit
open scoped Pointwise IsMulCommutative
universe u
variable {G : Type u} [Group G]

public theorem card_zpowers_le_two_of_sq {y : G} (hy : y ^ 2 = 1) :
    Nat.card (Subgroup.zpowers y) ≤ 2 := by
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one hy)

end CFSG.Quasithin.F112Crit

namespace CFSG.OddStandard.ChengHeld.SFacts4Aux
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.HardMathSupport.Foote.E27.map_card_aux (S : Subgroup G) (K : Subgroup ↥S) : Nat.card (K.map S.subtype) = Nat.card K :=
  card_map_of_injective S.subtype_injective

end CFSG.OddStandard.ChengHeld.SFacts4Aux

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup

public theorem _root_.CFSG.OddStandard.ChengHeld.mem_zpowers_sub_iff {P : Type} [Group P] {Q : Subgroup P} {a x : Q} :
    x ∈ zpowers a ↔ (x : P) ∈ zpowers (a : P) := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← hm]; simp⟩
  · intro hx
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG

public lemma mfc_mulAut_congr_symm {G H : Type*} [Group G] [Group H] (ϕ : G ≃* H)
    (f : MulAut H) (g : G) : ((MulAut.congr ϕ).symm f) g = ϕ.symm (f (ϕ g)) := rfl

end CFSG

namespace CFSG

public theorem bru_mem_normalizer_comap {X M : Type} [Group X] [Group M] (ψ : X ≃* M)
    (V : Subgroup M) (y : X) :
    y ∈ Subgroup.normalizer ((V.comap ψ.toMonoidHom : Subgroup X) : Set X) ↔
      ψ y ∈ Subgroup.normalizer (V : Set M) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h m
    obtain ⟨t, rfl⟩ := ψ.surjective m
    have ht := h t
    simpa [Subgroup.mem_comap] using ht
  · intro h t
    have ht := h (ψ t)
    simpa [Subgroup.mem_comap] using ht

end CFSG

namespace CFSG.StandardType.FrameRoute.FS81

public theorem mem_of_conj_mem_of_centralizer_le_aux {G : Type} [Group G] {Y : Subgroup G}
    {b z g : G} (hC : Subgroup.centralizer ({b} : Set G) ≤ Y)
    (hfus : ∀ g : G, g * b * g⁻¹ ∈ Y → ∃ y ∈ Y, g * b * g⁻¹ = y * b * y⁻¹)
    (hz : ∃ y ∈ Y, z = y * b * y⁻¹) (hg : g * z * g⁻¹ ∈ Y) : g ∈ Y := by
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 : (g * y) * b * (g * y)⁻¹ ∈ Y := by
    have h : (g * y) * b * (g * y)⁻¹ = g * (y * b * y⁻¹) * g⁻¹ := by group
    rw [h]
    exact hg
  obtain ⟨y₁, hy₁, h2⟩ := hfus (g * y) h1
  have h3 : y₁⁻¹ * (g * y) ∈ Subgroup.centralizer ({b} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    calc h * (y₁⁻¹ * (g * y)) = y₁⁻¹ * (y₁ * h * y₁⁻¹) * (g * y) := by group
      _ = y₁⁻¹ * ((g * y) * h * (g * y)⁻¹) * (g * y) := by rw [h2]
      _ = (y₁⁻¹ * (g * y)) * h := by group
  have h4 : y₁ * (y₁⁻¹ * (g * y)) * y⁻¹ ∈ Y :=
    Y.mul_mem (Y.mul_mem hy₁ (hC h3)) (Y.inv_mem hy)
  simpa using h4

end CFSG.StandardType.FrameRoute.FS81

namespace CFSG
universe u

open scoped commutatorElement in
open Subgroup in
public theorem characteristic_map_equiv_eq {P : Type u} [Group P] (Q : Subgroup P) [Q.Characteristic] (σ : MulAut P) :
    Q.map (σ : P →* P) = Q :=
  Subgroup.characteristic_iff_map_eq.mp inferInstance σ

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22s
open Subgroup
variable {X : Type} [Group X]

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22s

namespace CFSG.LocalAnalysis.GLTheoremA.H301B

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.SolvNone.map_conj_eq_of_mem_normalizer_l28 {G : Type*} [Group G] {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) : K.map (MulAut.conj g).toMonoidHom = K := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 hg y).1 hy
  · intro hx
    refine ⟨g⁻¹ * x * g, (Subgroup.mem_normalizer_iff.1 hg _).2 ?_, by group⟩
    rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]

end CFSG.LocalAnalysis.GLTheoremA.H301B

namespace CFSG.Quasithin.G8
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.eq_one_of_mem_of_isPGroup_of_odd {R X : Subgroup G} (hR : IsPGroup 2 R) (hX : Odd (Nat.card X))
    {x : G} (hxR : x ∈ R) (hxX : x ∈ X) : x = 1 := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hR ⟨x, hxR⟩
  have h1 : orderOf x = 2 ^ k := by rw [← Subgroup.orderOf_mk x hxR]; exact hk
  have h2 : orderOf x ∣ Nat.card X := Subgroup.orderOf_dvd_natCard X hxX
  have hcop : Nat.Coprime (2 ^ k) (Nat.card X) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hX)
  have h3 : orderOf x ∣ 1 := by
    have h4 : orderOf x ∣ 2 ^ k := by rw [h1]
    have := Nat.dvd_gcd h4 h2
    rwa [hcop.gcd_eq_one] at this
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

end CFSG.Quasithin.G8

namespace CFSG.ShultStronglyClosedTI.UnitaryExcluded

end CFSG.ShultStronglyClosedTI.UnitaryExcluded

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem inf_centralizer_ne_bot_of_le [Finite G] {P W : Subgroup G} (hP : IsPGroup 2 P)
    (hWP : W ≤ P) (hnorm : P ≤ Subgroup.normalizer (W : Set G)) (hW : W ≠ ⊥) :
    W ⊓ Subgroup.centralizer (P : Set G) ≠ ⊥ := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hnormal : (W.subgroupOf P).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  have hne : W.subgroupOf P ≠ ⊥ := by
    intro h
    apply hW
    rw [← Subgroup.map_subgroupOf_eq_of_le hWP, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hyC : (y : G) ∈ Subgroup.centralizer (P : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)
  intro h
  have hmem : (y : G) ∈ W ⊓ Subgroup.centralizer (P : Set G) := ⟨hy.1, hyC⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact hy1 (Subtype.ext (Subtype.ext hmem))

end CFSG

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma mk'_eq_mk'_of_inv_mul_mem {ℰ E₀ : Subgroup G} [(E₀.subgroupOf ℰ).Normal]
    {x d : G} (hx : x ∈ ℰ) (hd : d ∈ ℰ) (h : x⁻¹ * d ∈ E₀) :
    QuotientGroup.mk' (E₀.subgroupOf ℰ) ⟨x, hx⟩ =
      QuotientGroup.mk' (E₀.subgroupOf ℰ) ⟨d, hd⟩ := by
  change ((⟨x, hx⟩ : ↥ℰ) : ↥ℰ ⧸ (E₀.subgroupOf ℰ)) =
    ((⟨d, hd⟩ : ↥ℰ) : ↥ℰ ⧸ (E₀.subgroupOf ℰ))
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa using h

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG

end CFSG

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG.StandardType

public theorem _root_.CFSG.exists_noncomm_of_mulEquiv' {R R' : Type*} [Group R] [Group R'] (e : R ≃* R')
    (h : ∃ a b : R, a * b ≠ b * a) : ∃ a b : R', a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨e a, e b, fun h' => hab (e.injective ?_)⟩
  rw [map_mul, map_mul, h']

end CFSG.StandardType

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer {V : Subgroup G} {x c : G}
    (hx : x ∈ Subgroup.normalizer (V : Set G)) (hc : c ∈ Subgroup.centralizer (V : Set G)) :
    x * c * x⁻¹ ∈ Subgroup.centralizer (V : Set G) :=
  (Subgroup.mem_normalizer_iff.mp ((Subgroup.normal_subgroupOf_iff_le_normalizer
    (Subgroup.centralizer_le_normalizer _)).mp
      (Subgroup.normal_subgroupOf_centralizer_normalizer _) hx) c).mp hc

end CFSG

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem _root_.CFSG.StandardType.ggQ2s08t1c_map_conj_map_conj_inv (A : Subgroup G) (g : G) :
    (A.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = A := by
  rw [← RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, inv_mul_cancel]
  ext x
  simp

end CFSG.AGLEmbedding

namespace CFSG.ClassicalInvolution.ModelFacts
open scoped Matrix
variable {K : Type*} [Group K]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG

open Subgroup in
public theorem centralizer_map_mulEquiv_toMonoidHom {H K : Type*} [Group H] [Group K] (e : H ≃* K)
    (Q : Subgroup H) :
    centralizer ((Q.map e.toMonoidHom : Subgroup K) : Set K) =
      (centralizer (Q : Set H)).map e.toMonoidHom := by
  ext k
  rw [Subgroup.mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h q hq
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact h (e q) ⟨q, hq, rfl⟩
  · rintro h _ ⟨q, hq, rfl⟩
    have := congrArg e (h q hq)
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at this

end CFSG

namespace CFSG
variable {X : Type} [Group X]

public theorem zb_relIndex_sup {A B : Subgroup X}
    (hB : B ≤ Subgroup.normalizer (A : Set X)) : A.relIndex (A ⊔ B) = A.relIndex B := by
  have hA : A ≤ A ⊔ B := le_sup_left
  have hBL : B ≤ A ⊔ B := le_sup_right
  have : (A.subgroupOf (A ⊔ B)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hA).mpr (sup_le Subgroup.le_normalizer hB)
  have h1 := Subgroup.relIndex_sup_left (B.subgroupOf (A ⊔ B)) (A.subgroupOf (A ⊔ B))
  rw [← Subgroup.subgroupOf_sup hA hBL, Subgroup.subgroupOf_self, Subgroup.relIndex_top_right,
    Subgroup.relIndex_subgroupOf hBL] at h1
  exact h1

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G] {Q : Subgroup G} {𝒬 : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c4v1_shp_card_subgroupOf (hQ : Q ≤ 𝒬) : Nat.card ↥(Q.subgroupOf 𝒬) = Nat.card Q := by
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ).toEquiv

end CFSG

namespace CFSG

public theorem _root_.CFSG.RankThree.Chevalley.exists_units_orderOf_eq_of_dvd_card_sub_one {K : Type} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hpK : p ∣ Nat.card K - 1) : ∃ a : Kˣ, orderOf a = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_units] at hpK
  exact exists_prime_orderOf_dvd_card' p hpK

end CFSG

namespace CFSG

open scoped Pointwise in
open Subgroup in
public theorem mulAut_smul_eq_map {C : Type*} [Group C] (α : MulAut C) (S : Subgroup C) :
    α • S = S.map α.toMonoidHom := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  rfl

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {Q : Type} [Group Q]

public theorem sd_commutator_mul_central {y y' k k' : Q} (hk : k ∈ center Q) (hk' : k' ∈ center Q) :
    ⁅y * k, y' * k'⁆ = ⁅y, y'⁆ := by
  have hc : ∀ g : Q, Commute k g := fun g => (Subgroup.mem_center_iff.1 hk g).symm
  have hc' : ∀ g : Q, Commute k' g := fun g => (Subgroup.mem_center_iff.1 hk' g).symm
  rw [commutatorElement_mul_left_eq_conj_mul, (hc _).commutator_eq, mul_one, mul_inv_cancel,
    one_mul, commutatorElement_mul_right_eq_mul_conj, ((hc' _).symm).commutator_eq, mul_one,
    mul_inv_cancel_right]

end CFSG

namespace CFSG.LocalAnalysis.WeakClosure81

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG

public lemma commutator_map_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    (commutator X).map e.toMonoidHom = commutator Y := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective]
  rfl

end CFSG

namespace CFSG
universe u

open scoped Pointwise in
public theorem subgroup_normalizer_map {G : Type u} [Group G] (H : Subgroup G)
    (W : Subgroup H) :
    (Subgroup.normalizer (W : Set H)).map H.subtype =
      H ⊓ Subgroup.normalizer (W.map H.subtype : Set G) := by
  have h := Subgroup.comap_normalizer_eq_of_le_range (f := H.subtype)
    (H := W.map H.subtype) (by rw [Subgroup.range_subtype]; exact Subgroup.map_subtype_le _)
  rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective] at h
  have hm := congrArg (Subgroup.map H.subtype) h
  rw [Subgroup.comap_subtype, Subgroup.subgroupOf_map_subtype, inf_comm] at hm
  exact hm.symm

end CFSG

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.kbr_not_isPGroup_of_simple {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : ∃ a b : T, a * b ≠ b * a) : ¬ IsPGroup 2 T := by
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt := h2.bot_lt_center
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
  · exact absurd h hlt.ne'
  · obtain ⟨a, b, hab⟩ := hT
    exact hab (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)

end CFSG

namespace CFSG.CGT.Foote82
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k891centaz_map_conj_self {M : Subgroup G} {ℓ : G} (hℓ : ℓ ∈ M) :
    M.map (MulAut.conj ℓ).toMonoidHom = M := by
  ext x
  refine ⟨?_, fun hx => ⟨ℓ⁻¹ * x * ℓ, mul_mem (mul_mem (inv_mem hℓ) hx) hℓ, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact mul_mem (mul_mem hℓ hy) (inv_mem hℓ)
  · show ℓ * (ℓ⁻¹ * x * ℓ) * ℓ⁻¹ = x
    group

end CFSG.CGT.Foote82

namespace CFSG.ComponentClassification.GrSLit.GrS4
open CFSG
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem card_sup_mul_inf_eq_mul_of_normalizes {H K : Subgroup G} (hK : H ≤ normalizer (K : Set G)) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have h1 := relIndex_mul_card (H := H) (K := H ⊔ K)
  have h2 := relIndex_mul_card (H := H ⊓ K) (K := K)
  rw [inf_eq_left.mpr (le_sup_left : H ≤ H ⊔ K)] at h1
  rw [inf_eq_left.mpr (inf_le_right : H ⊓ K ≤ K)] at h2
  rw [relIndex_sup_eq_relIndex_inf_of_normalizes hK] at h1
  rw [← h1, ← h2]
  ring

end CFSG.ComponentClassification.GrSLit.GrS4

namespace CFSG.RankThree.PartOne.LIT

public theorem natCast_ne_zero_of_charTwo {F : Type*} [Field F] [CharP F 2] {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) : (r : F) ≠ 0 := by
  intro h
  have h2 : 2 ∣ r := (CharP.cast_eq_zero_iff F 2 r).mp h
  exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2).symm

end CFSG.RankThree.PartOne.LIT

namespace CFSG
variable {X : Type*} [Group X]

public theorem szb_comm_of_isMulComm {A : Subgroup X} (hA : IsMulCommutative A) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : x * y = y * x :=
  congrArg Subtype.val (hA.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end CFSG

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_Three_card_eq_card_map_mul_card_ker {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (H : Subgroup X) : Nat.card ↥H = Nat.card ↥(H.map f) * Nat.card ↥(H ⊓ f.ker) := by
  have h := Subgroup.relIndex_mul_card f.ker H
  rw [Subgroup.relIndex_ker, inf_comm] at h
  exact h.symm

end CFSG

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.mem_sup_exists_mul_of_le_normalizer_aux {H K : Subgroup G}
    (h : H ≤ normalizer (K : Set G)) {x : G} :
    x ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  change x ∈ (↑(H ⊔ K) : Set G) ↔ ∃ a ∈ H, ∃ b ∈ K, x = a * b
  rw [Subgroup.coe_mul_of_left_le_normalizer_right H K h, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a, ha, b, hb, hab.symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

public theorem _root_.CFSG.add_one_le_pow_succ_of_two_le {q n : ℕ} (hq : 2 ≤ q) : q ^ n + 1 ≤ q ^ (n + 1) := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have h2 : q ^ n + 1 ≤ q ^ n * 2 := by
    calc q ^ n + 1 ≤ q ^ n + q ^ n := Nat.add_le_add_left h1 _
      _ = q ^ n * 2 := by ring
  calc q ^ n + 1 ≤ q ^ n * 2 := h2
    _ ≤ q ^ n * q := Nat.mul_le_mul_left _ hq
    _ = q ^ (n + 1) := by ring

end CFSG.LocalAnalysis.UniquenessCase.UC22.NoTransv

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem class_two_pow (x y : G) (hx : Commute ⁅y, x⁆ x) (hy : Commute ⁅y, x⁆ y) (n : ℕ) :
    (x * y) ^ n = ⁅y, x⁆ ^ n.choose 2 * (x ^ n * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ n * ⁅y, x⁆ ^ n = ⁅y, x⁆ ^ n * x ^ n := ((hx.pow_pow n n).symm).eq
    have h2 : (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ _ _
    have h3 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    calc (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := h2
      _ = ⁅y, x⁆ ^ n.choose 2 * (x ^ n * (y ^ n * x) * y) := by rw [ih]; group
      _ = ⁅y, x⁆ ^ n.choose 2 * (x ^ n * (⁅y, x⁆ ^ n * (x * y ^ n)) * y) := by
        rw [class_two_pow_aux x y hx hy n]
      _ = ⁅y, x⁆ ^ n.choose 2 * (⁅y, x⁆ ^ n * (x ^ n * (x * y ^ n)) * y) := by
        rw [← mul_assoc (x ^ n), h1]; group
      _ = ⁅y, x⁆ ^ (n + 1).choose 2 * (x ^ (n + 1) * y ^ (n + 1)) := by
        rw [h3]; group

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem mem_normalizer_map_conj_of_conj_mem {A : Subgroup G} {a g : G}
    (h : a⁻¹ * g * a ∈ Subgroup.normalizer (A : Set G)) :
    g ∈ Subgroup.normalizer ((A.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) := by
  have h' : A.map (MulAut.conj (a⁻¹ * g * a)).toMonoidHom = A :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp h
  have h1 : (A.map (MulAut.conj a).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      A.map (MulAut.conj a).toMonoidHom := by
    rw [← RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, show g * a = a * (a⁻¹ * g * a) by group, RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, h']
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h1

end CFSG.AGLEmbedding

namespace CFSG
universe u
variable {G : Type u} [Group G]

public theorem conjg_mono {Q Q₁ : Subgroup G} (h : Q ≤ Q₁) (k : G) :
    Q.map (MulAut.conj k⁻¹).toMonoidHom ≤ Q₁.map (MulAut.conj k⁻¹).toMonoidHom :=
  Subgroup.map_mono h

end CFSG

namespace CFSG
universe u
variable {G : Type u} [Group G]

public theorem conjg_conjg (Q : Subgroup G) (h l : G) :
    (Q.map (MulAut.conj h⁻¹).toMonoidHom).map (MulAut.conj l⁻¹).toMonoidHom =
      Q.map (MulAut.conj (h * l)⁻¹).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext y
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev,
    inv_inv, mul_assoc]

end CFSG

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p2214_inf_eq_bot_of_odd {X : Type} [Group X] [Finite X] {B S : Subgroup X}
    (hBodd : Odd (Nat.card ↥B)) (hS : IsPGroup 2 ↥S) : B ⊓ S = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hS.exists_card_eq
  have hdB : Nat.card ↥(B ⊓ S) ∣ Nat.card ↥B := Subgroup.card_dvd_of_le inf_le_left
  have hdS : Nat.card ↥(B ⊓ S) ∣ 2 ^ k := hk ▸ Subgroup.card_dvd_of_le inf_le_right
  have hcop : Nat.Coprime (Nat.card ↥B) (2 ^ k) :=
    (Nat.coprime_two_left.2 hBodd).symm.pow_right k
  have h1 : Nat.card ↥(B ⊓ S) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdB hdS
  exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.1 h1)

end CFSG

namespace CFSG.RankThree.PartTwo.Sec20
variable {G : Type*} [Group G]

public theorem orderOf_eq_of_isConj {x y : G} (h : IsConj x y) : orderOf y = orderOf x := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc, Monster.GMS.orderOf_conj_aux]

end CFSG.RankThree.PartTwo.Sec20

namespace CFSG.OddStandard.HigherRank.YamadaG23

public lemma jf_exists_ne_two {α : Type*} [Finite α] (h : 3 ≤ Nat.card α) (a b : α) :
    ∃ c : α, c ≠ a ∧ c ≠ b := by
  classical
  have : Fintype α := Fintype.ofFinite α
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset α) ⊆ {a, b} := by
    intro c _
    by_cases h : c = a
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hcon c h)))
  have hcard : Fintype.card α ≤ 2 :=
    calc Fintype.card α = (Finset.univ : Finset α).card := Finset.card_univ.symm
      _ ≤ ({a, b} : Finset α).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  rw [Fintype.card_eq_nat_card] at hcard
  omega

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG

public theorem m6e8_three_le_card_of_pairwise {α : Type} [Finite α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hcard : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  calc 3 = ({a, b, c} : Finset α).card := hcard.symm
    _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Nat.card α := by rw [Finset.card_univ, Nat.card_eq_fintype_card]

end CFSG

namespace CFSG

public theorem eq_one_of_odd_of_two {H : Type*} [Group H] {r : H} {m j : ℕ} (hm : Odd m)
    (h1 : r ^ m = 1) (h2 : r ^ (2 ^ j) = 1) : r = 1 := by
  have h := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rwa [((Nat.coprime_two_right.2 hm).pow_right j).gcd_eq_one, pow_one] at h

end CFSG

namespace CFSG.RepresentationTheory.SzMartineau

end CFSG.RepresentationTheory.SzMartineau

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.isPGroup_zpowers_of_orderOf_two {x : G} (hx : orderOf x = 2) :
    IsPGroup 2 (Subgroup.zpowers x) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])

end CFSG.ABGTheoremB

namespace CFSG

public theorem rcfa_cube_root {K' : Type} [Field K'] [Finite K'] (h : 3 ∣ Nat.card K' - 1) :
    ∃ x : K', x ^ 3 = 1 ∧ x ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ Nat.card K'ˣ := by rw [Nat.card_units]; exact h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  refine ⟨(g : K'), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, hg3, Units.val_one]
  · intro h1
    have hg1 : g = 1 := Units.ext h1
    rw [hg1, orderOf_one] at hg
    norm_num at hg

end CFSG

namespace CFSG

public theorem _root_.CFSG.StandardType.USixTwo.cube_unit_eq_one {L : Type} [Field L] [Finite L] (hL : Nat.card L = 4)
    (t : Lˣ) : t ^ 3 = 1 := by
  have h : Nat.card Lˣ = 3 := by rw [Nat.card_units, hL]
  rw [← h]
  exact pow_card_eq_one'

end CFSG

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.relIndex_sup_eq_inf {S M : Subgroup G}
    (hSM : S ≤ Subgroup.normalizer (M : Set G)) :
    M.relIndex (S ⊔ M) = (S ⊓ M).relIndex S := by
  have h1 := Subgroup.relIndex_mul_relIndex (S ⊓ M) S (S ⊔ M) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (S ⊓ M) M (S ⊔ M) inf_le_right le_sup_right
  rw [relIndex_sup_eq_relIndex_inf_of_normalizes hSM] at h1
  have hpos : (S ⊓ M).relIndex M ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos)
  rw [h2, ← h1, mul_comm]

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.StandardType.TorDNs

public theorem dnsRot_add_self {F : Type} [Field F] [CharP F 2] {V : Type} [AddCommGroup V]
    [Module F V] (x : V) : x + x = 0 := by
  have h : x + x = ((1 : F) + 1) • x := by rw [add_smul, one_smul]
  rw [h, one_add_one_eq_two, CharTwo.two_eq_zero, zero_smul]

end CFSG.StandardType.TorDNs

namespace CFSG

public theorem sq_sub_one_eq_3a {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, Nat.one_le_pow 2 _ hq]
  ring

end CFSG

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.K148

public theorem _root_.CFSG.GH74.Uniqueness.SU.SU5.card_le_card_of_subset_finset {M : Type*} [Group M] {K : Subgroup M} {F : Finset M}
    (h : ∀ z ∈ K, z ∈ F) : Nat.card K ≤ F.card :=
  (Nat.card_le_card_of_injective (fun z : K => (⟨z, h z z.2⟩ : F))
    fun _ _ hab => Subtype.ext (congrArg (fun w : F => (w : M)) hab)).trans_eq
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

end CFSG.LocalAnalysis.UniquenessCase.UC22.K148

namespace CFSG

public theorem _root_.CFSG.QuasithinUnique.Setup.X5.eq_one_of_involution_mem_odd {G : Type*} [Group G] {Z : Subgroup G}
    (hZodd : Odd (Nat.card Z)) {z : G} (hz : z ∈ Z) (hzz : z * z = 1) : z = 1 := by
  have h1 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hzz)
  have h2 : orderOf z ∣ Nat.card Z := by
    have := orderOf_dvd_natCard (⟨z, hz⟩ : Z)
    rwa [Subgroup.orderOf_mk] at this
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.2 hZodd) h1 h2)

end CFSG

namespace CFSG

end CFSG

namespace CFSG.RankThree.PartOne.Q1327T.R8

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I167.exc_not_dvd_two_pow {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 ^ f := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))

end CFSG.RankThree.PartOne.Q1327T.R8

namespace CFSG

public theorem _root_.CFSG.SectionRank.QTK.not_dvd_four_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 4 := fun h4 => hp2 (by
  have h1 : p ∣ 2 ^ 2 := by norm_num; exact h4
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1))

end CFSG

namespace CFSG

public theorem trace_zpow_invariant {G A : Type*} [Group G] [Group A] (N : G →* A) (φ : MulAut G)
    (h : ∀ g, N (φ g) = N g) (j : ℤ) (g : G) : N ((φ ^ j) g) = N g := by
  induction j using Int.induction_on generalizing g with
  | zero => simp
  | succ i ih => rw [zpow_add_one, MulAut.mul_apply, ih, h]
  | pred i ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih, ← h (φ⁻¹ g), MulAut.apply_inv_self]

end CFSG

namespace CFSG.EvenSporadicStandard.Co2Std.Exclusion

public theorem mulAut_congr_apply {A A' : Type*} [Group A] [Group A'] (e : A ≃* A')
    (f : MulAut A) (a' : A') : MulAut.congr e f a' = e (f (e.symm a')) := rfl

end CFSG.EvenSporadicStandard.Co2Std.Exclusion

namespace CFSG.AGLEmbedding.FixedThree

end CFSG.AGLEmbedding.FixedThree

namespace CFSG

public theorem map_conj_inv_map_conj_eq {X : Type*} [Group X] (g : X) (A : Subgroup X) :
    (A.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = A := by
  have e : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id X := by
    ext x
    simp [mul_assoc]
  rw [Subgroup.map_map, e, Subgroup.map_id]

end CFSG

namespace CFSG
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem nilpotent_of_ambient_commutator_le_center (target : Subgroup GroupType)
    (central : ⁅target, target⁆ ≤ Subgroup.center GroupType) : Group.IsNilpotent target := by
  apply Group.IsNilpotent.mk
  refine ⟨2, top_unique ?_⟩
  intro element _
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro other
  rw [Subgroup.upperCentralSeries_one]
  apply Subgroup.mem_center_iff.mpr
  intro third
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp
    (central (Subgroup.commutator_mem_commutator element.property other.property)) third.val

end CFSG

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isSolvable_sup_pGroup [Finite G] {K Q : Subgroup G} (hQ : IsPGroup 2 Q)
    (hQK : Q ≤ Subgroup.normalizer (K : Set G)) (hK : Group.IsSolvable ↥K) :
    Group.IsSolvable ↥(K ⊔ Q) := by
  have hQs : Group.IsSolvable ↥Q := by
    have := hQ.isNilpotent
    infer_instance
  have hnorm : (K.subgroupOf (Q ⊔ K)).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer hQK
  have hnormD : (K.subgroupOf Q).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hQK
  have hker : (QuotientGroup.mk' (K.subgroupOf (Q ⊔ K))).ker ≤
      (K.subgroupOf (Q ⊔ K)).subtype.range := by
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
  let e₁ := Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ Q ⊔ K)
  have h1 : Group.IsSolvable ↥(K.subgroupOf (Q ⊔ K)) :=
    Group.isSolvable_of_surjective (f := e₁.symm.toMonoidHom) e₁.symm.surjective
  let e₂ := QuotientGroup.quotientInfEquivProdNormalizerQuotient Q K hQK
  have h2 : Group.IsSolvable (↥(Q ⊔ K) ⧸ K.subgroupOf (Q ⊔ K)) := by
    have : Group.IsSolvable (↥Q ⧸ K.subgroupOf Q) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective _)
    exact Group.isSolvable_of_surjective (f := e₂.toMonoidHom) e₂.surjective
  have := Group.isSolvable_of_ker_le_range _ _ hker
  rwa [sup_comm] at this

end CFSG

namespace CFSG.GH74.GLS.TwoThin
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

omit [Group G] in
public theorem card_subgroupOf_eq {G : Type*} [Group G] {A T : Subgroup G} (h : A ≤ T) :
    Nat.card ↥(A.subgroupOf T) = Nat.card ↥A :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

end CFSG.GH74.GLS.TwoThin

namespace CFSG.RankThree.GF2n.Stroth80
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

public theorem isPGroup_two_zpowers_of_sq {k : X} (hk : k * k = 1) : IsPGroup 2 (zpowers k) := by
  have hk2 : k ^ 2 = 1 := by
    rw [pow_two]
    exact hk
  have hord : orderOf k ∣ 2 := orderOf_dvd_of_pow_eq_one hk2
  rw [IsPGroup.iff_card]
  rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h1
  · exact ⟨0, by simp [Nat.card_zpowers, h1]⟩
  · exact ⟨1, by simp [Nat.card_zpowers, h1]⟩

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

public theorem conj_mem_map_conj {X : Subgroup G} {g x : G} (hx : x ∈ X) :
    g * x * g⁻¹ ∈ X.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_map_conj {X : Subgroup G} {g x : G} :
    x ∈ X.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG.SignalizerFunctorTheorem.Glauberman
variable {G : Type*} [Group G]

public theorem map_symm_map (f : G ≃* G) (K : Subgroup G) :
    (K.map f.symm.toMonoidHom).map f.toMonoidHom = K :=
  f.mapSubgroup.apply_symm_apply K

end CFSG.SignalizerFunctorTheorem.Glauberman

namespace CFSG.Quasithin.Asc81c.Pf
variable {W : Type*} [CommGroup W]

public theorem inv_apply_eq_of_apply_eq {x : MulAut W} {v : W} (h : x v = v) : x⁻¹ v = v := by
  calc x⁻¹ v = x⁻¹ (x v) := by rw [h]
    _ = v := by rw [MulAut.inv_apply_self]

end CFSG.Quasithin.Asc81c.Pf

namespace CFSG.RankThree.PartOne.Census3
variable {K : Type} [Field K]

public theorem two_ne_zero_of_charP {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h0
  have := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h0)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)

end CFSG.RankThree.PartOne.Census3

namespace CFSG.Quasithin.H13.S126T2

public theorem isSolvable_of_isPGroup {Δ : Type*} [Group Δ] [Finite Δ] {B : Subgroup Δ}
    (hB : IsPGroup 2 B) : Group.IsSolvable B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hB.isNilpotent
  infer_instance

end CFSG.Quasithin.H13.S126T2

namespace CFSG.Quasithin.B2F
universe u
variable {G : Type u} [Group G]

public theorem isPGroup_zpowers [Finite G] {a : G} {k : ℕ} (h : a ^ 2 ^ k = 1) : IsPGroup 2 (Subgroup.zpowers a) := by
  have h1 : orderOf a ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  exact IsPGroup.iff_card.2 ⟨j, by rw [Nat.card_zpowers, hj]⟩

end CFSG.Quasithin.B2F

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.EvenBN.G2.le_normalizer_of_conj_mem {X Y : Subgroup G} (h : ∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ ∈ Y) :
    X ≤ Subgroup.normalizer (Y : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => h x hx y hy, fun hy => ?_⟩
  have := h x⁻¹ (X.inv_mem hx) _ hy
  simpa [mul_assoc] using this

end CFSG.Quasithin

namespace CFSG.RankThree.PartOne.KFCL
open scoped commutatorElement
variable {Γ : Type*} {Γ' : Type*} [Group Γ] [Group Γ']

public theorem map_conj_map (φ : Γ ≃* Γ') (w : Γ) (H : Subgroup Γ) :
    (H.map φ.toMonoidHom).map (MulAut.conj (φ w)).toMonoidHom =
      (H.map (MulAut.conj w).toMonoidHom).map φ.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end CFSG.RankThree.PartOne.KFCL

namespace CFSG.Semidihedral.Principal.FivePowerColumn
open scoped BigOperators Classical
universe u
variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
public theorem orderOf_conj (c x : G) : orderOf (c⁻¹ * x * c) = orderOf x := by
  have h := (MulAut.conj c⁻¹).orderOf_eq x
  rwa [MulAut.conj_apply, inv_inv] at h

end CFSG.Semidihedral.Principal.FivePowerColumn

namespace CFSG.GroupTheory.FT63ChII
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem lt_inf_normalizer_of_lt {q : ℕ} [Fact q.Prime] {Q S : Subgroup G} (hS : IsPGroup q S)
    (hQS : Q < S) : Q < S ⊓ normalizer (Q : Set G) := by
  have : Group.IsNilpotent S := hS.isNilpotent
  have hlt : Q.subgroupOf S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact hQS.ne (le_antisymm hQS.le (subgroupOf_eq_top.1 h))
  obtain ⟨x, hxN, hxQ⟩ := exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  rw [← subgroupOf_normalizer_eq hQS.le] at hxN
  refine lt_of_le_of_ne (le_inf hQS.le le_normalizer) fun h => hxQ ?_
  have hx : (x : G) ∈ S ⊓ normalizer (Q : Set G) := mem_inf.2 ⟨x.2, hxN⟩
  rw [← h] at hx
  exact hx

end CFSG.GroupTheory.FT63ChII

namespace CFSG.RankThree.PartTwo.Sec21.FF79

public theorem two_pow_mod_three (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    omega

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.QuasithinUnique.A5
variable {G : Type*} [Group G]

public theorem eq_one_of_two_pow_of_odd {x : G} {k b : ℕ} (hb : Odd b) (hk : x ^ 2 ^ k = 1)
    (hodd : x ^ b = 1) : x = 1 := by
  have h1 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hodd
  have hcop : Nat.Coprime (2 ^ k) b := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hb)
  have : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  exact orderOf_eq_one_iff.mp this

end CFSG.QuasithinUnique.A5

namespace CFSG.Quasithin.H13.L32A.TJ1
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_mul_card_inf {X N : Subgroup G} (hXN : X ≤ Subgroup.normalizer (N : Set G)) :
    Nat.card (X ⊔ N : Subgroup G) * Nat.card (X ⊓ N : Subgroup G) = Nat.card X * Nat.card N := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hXN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hXN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient X N hXN
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf X)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (X ⊔ N))
  have h3 : Nat.card (N.subgroupOf X) = Nat.card (X ⊓ N : Subgroup G) := by
    rw [← Subgroup.card_map_of_injective X.subtype_injective, Subgroup.subgroupOf_map_subtype,
      inf_comm]
  have h4 : Nat.card (N.subgroupOf (X ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [h2, h4, h1, h3, Nat.card_congr e.toEquiv]
  ring

end CFSG.Quasithin.H13.L32A.TJ1

namespace CFSG.Quasithin.H13.NQRigid

public theorem isPGroup_two_of_card_dvd {A : Type*} [Group A] {k : ℕ} (h : Nat.card A ∣ 2 ^ k) :
    IsPGroup 2 A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact IsPGroup.of_card hj

end CFSG.Quasithin.H13.NQRigid

namespace CFSG.StandardType.GGFF
open scoped Pointwise
variable {G : Type} [Group G]

public lemma alpha_three {ρ : G} (hρ3 : ρ ^ 3 = 1) (t : G) :
    ρ * (ρ * (ρ * t * ρ⁻¹) * ρ⁻¹) * ρ⁻¹ = t := by
  have h : ρ * ρ * ρ = 1 := by
    simpa [pow_succ, mul_assoc] using hρ3
  calc
    ρ * (ρ * (ρ * t * ρ⁻¹) * ρ⁻¹) * ρ⁻¹
        = (ρ * ρ * ρ) * t * (ρ * ρ * ρ)⁻¹ := by group
    _ = t := by rw [h, one_mul, inv_one, mul_one]

end CFSG.StandardType.GGFF

namespace CFSG.QuasithinUnique.Lin2
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem relIndex_sup_of_le_normalizer {B A : Subgroup G} (hA : A ≤ Subgroup.normalizer (B : Set G)) :
    B.relIndex (A ⊔ B) = B.relIndex A := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hA
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hA
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B hA).toEquiv.symm

end CFSG.QuasithinUnique.Lin2

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem card_sup_mul_card_inf [Finite G] {A B : Subgroup G}
    (hAB : A ≤ normalizer (B : Set G)) :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  set M := A ⊔ B with hM
  have hBM : B ≤ M := le_sup_right
  have hAM : A ≤ M := le_sup_left
  have hMN : M ≤ normalizer (B : Set G) := sup_le hAB le_normalizer
  have : (B.subgroupOf M).Normal := (normal_subgroupOf_iff_le_normalizer hBM).mpr hMN
  have h1 := Subgroup.relIndex_sup_right (A.subgroupOf M) (B.subgroupOf M)
  have htop : A.subgroupOf M ⊔ B.subgroupOf M = ⊤ := by
    rw [← subgroupOf_sup hAM hBM]
    exact subgroupOf_self M
  rw [htop, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hAM] at h1
  have h2 : Nat.card M = Nat.card B * (B.subgroupOf M).index := by
    rw [← Subgroup.card_mul_index (B.subgroupOf M)]
    congr 1
    exact Nat.card_congr (subgroupOfEquivOfLe hBM).toEquiv
  have h3 := Subgroup.relIndex_mul_card B A
  rw [inf_comm] at h3
  rw [h2, h1, ← h3]
  ring

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd

namespace CFSG.LieType.CentralExt

public theorem not_dvd_card_of_isPGroup_two {K : Type*} [Group K] [Finite K] (hK : IsPGroup 2 K)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬p ∣ Nat.card K := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hK
  rw [hm]
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))

end CFSG.LieType.CentralExt

namespace CFSG.GroupTheory.CoprimeActionSupport
open Subgroup
variable {G : Type*} [Group G]

public lemma exists_pow_eq_mul_pow {C : Subgroup G} {c y : G} (hc : c ∈ C)
    (hy : y ∈ normalizer (C : Set G)) (k : ℕ) : ∃ d ∈ C, (c * y) ^ k = d * y ^ k := by
  induction k with
  | zero => exact ⟨1, C.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd, hdk⟩ := ih
    have hyk : y ^ k ∈ normalizer (C : Set G) := (normalizer (C : Set G)).pow_mem hy k
    have hconj : y ^ k * c * (y ^ k)⁻¹ ∈ C :=
      (Subgroup.le_normalizer_iff (H := normalizer (C : Set G)) (K := C)).mp le_rfl
        (y ^ k) hyk c hc
    refine ⟨d * (y ^ k * c * (y ^ k)⁻¹), C.mul_mem hd hconj, ?_⟩
    calc (c * y) ^ (k + 1) = (d * y ^ k) * (c * y) := by rw [pow_succ, hdk]
      _ = d * (y ^ k * c * (y ^ k)⁻¹) * (y ^ k * y) := by group
      _ = d * (y ^ k * c * (y ^ k)⁻¹) * y ^ (k + 1) := by rw [pow_succ]

end CFSG.GroupTheory.CoprimeActionSupport

namespace CFSG.AGLEmbedding
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem map_conj_eq_of_map_conj_eq {K L U : Subgroup G}
    (hNU : K ⊓ Subgroup.normalizer (L : Set G) ≤ Subgroup.normalizer (U : Set G)) {k k' : G}
    (hk : k ∈ K) (hk' : k' ∈ K)
    (hL : L.map (MulAut.conj k).toMonoidHom = L.map (MulAut.conj k').toMonoidHom) :
    U.map (MulAut.conj k).toMonoidHom = U.map (MulAut.conj k').toMonoidHom := by
  have hL' : L.map (MulAut.conj (k⁻¹ * k')).toMonoidHom = L := by
    rw [RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, ← hL, ← RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, inv_mul_cancel]
    ext x
    simp
  have hU : U.map (MulAut.conj (k⁻¹ * k')).toMonoidHom = U :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (hNU ⟨K.mul_mem (K.inv_mem hk) hk', Subgroup.mem_normalizer_iff_map_conj_eq.mpr hL'⟩)
  rw [← mul_inv_cancel_left k k', RankThreeEvenClassification.Helpers.subgroup_map_conj_mul U k, hU]

end CFSG.AGLEmbedding

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_mul_left_of_commute {z u b : G} (hzu : Commute z u)
    (hzb : Commute z b) : ⁅z * u, b⁆ = ⁅u, b⁆ := by
  have h : z * (u * b * u⁻¹) = (u * b * u⁻¹) * z :=
    ((hzu.mul_right hzb).mul_right hzu.inv_right).eq
  calc ⁅z * u, b⁆ = (z * (u * b * u⁻¹)) * z⁻¹ * b⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ((u * b * u⁻¹) * z) * z⁻¹ * b⁻¹ := by rw [h]
    _ = ⁅u, b⁆ := by simp only [commutatorElement_def]; group

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

namespace CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs
variable {N : Type*} [Group N] [Finite N] {p : ℕ} [Fact p.Prime]

public theorem exists_mem_normalizer_not_mem {Q H : Subgroup N} (hQ : IsPGroup p Q) (hHQ : H ≤ Q)
    (hne : H ≠ Q) :
    ∃ x ∈ Q, x ∈ Subgroup.normalizer (H : Set N) ∧ x ∉ H := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hnc : NormalizerCondition Q := Group.normalizerCondition_of_isNilpotent
  have htop : H.subgroupOf Q ≠ ⊤ := by
    intro h
    exact hne (le_antisymm hHQ (Subgroup.subgroupOf_eq_top.mp h))
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt (hnc _ (lt_of_le_of_ne le_top htop))
  refine ⟨x, x.2, ?_, fun hxH => hxnot (Subgroup.mem_subgroupOf.mpr hxH)⟩
  have : x ∈ (Subgroup.normalizer (H : Set N)).subgroupOf Q := by
    rw [Subgroup.subgroupOf_normalizer_eq hHQ]
    exact hxN
  exact Subgroup.mem_subgroupOf.mp this

end CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs

namespace CFSG.GH74.Uniqueness.SU.KI7
variable {X : Type*} [Group X]

public theorem card_comap_of_surjective [Finite X] {Y : Type*} [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) (K : Subgroup Y) :
    Nat.card (K.comap f) = Nat.card f.ker * Nat.card K := by
  have := Finite.of_surjective f hf
  have h1 : (K.comap f).index = K.index := Subgroup.index_comap_of_surjective K hf
  have h2 : Nat.card (K.comap f) * (K.comap f).index = Nat.card X := Subgroup.card_mul_index _
  have h3 : Nat.card K * K.index = Nat.card Y := Subgroup.card_mul_index _
  have h4 : Nat.card f.ker * Nat.card Y = Nat.card X := Subgroup.card_ker_mul_card_of_surjective hf
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc Nat.card (K.comap f) * K.index = Nat.card X := by rw [← h1]; exact h2
    _ = Nat.card f.ker * (Nat.card K * K.index) := by rw [h3, h4]
    _ = Nat.card f.ker * Nat.card K * K.index := by ring

end CFSG.GH74.Uniqueness.SU.KI7

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.B6.le_normalizer_centralizer {H E : Subgroup G}
    (hHE : H ≤ Subgroup.normalizer (E : Set G)) :
    H ≤ Subgroup.normalizer (Subgroup.centralizer (E : Set G) : Set G) := by
  have key : ∀ x ∈ H, ∀ c ∈ Subgroup.centralizer (E : Set G),
      x * c * x⁻¹ ∈ Subgroup.centralizer (E : Set G) := by
    intro x hx c hc
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro e he
    have hmemE : x⁻¹ * e * x ∈ E :=
      ((Subgroup.mem_normalizer_iff''.mp (hHE hx)) e).mp he
    have hc' := hc (x⁻¹ * e * x) hmemE
    calc e * (x * c * x⁻¹) = x * ((x⁻¹ * e * x) * c) * x⁻¹ := by group
      _ = x * (c * (x⁻¹ * e * x)) * x⁻¹ := by rw [hc']
      _ = (x * c * x⁻¹) * e := by group
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro c
  exact ⟨key h hh c, fun hc => by
    have h' := key h⁻¹ (H.inv_mem hh) (h * c * h⁻¹) hc
    simpa [mul_assoc] using h'⟩

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.ComponentClassification.AschbacherTheorem3
variable {X : Type} [Group X]

public theorem card_sup_of_le_normalizer [Finite X] {A B : Subgroup X}
    (hB : B ≤ Subgroup.normalizer (A : Set X)) (hAB : A ⊓ B = ⊥) :
    Nat.card (A ⊔ B : Subgroup X) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.relIndex_mul_card A (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_left, zb_relIndex_sup hB, ← Subgroup.inf_relIndex_right,
    hAB, Subgroup.relIndex_bot_left] at h1
  rw [← h1, mul_comm]

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.Wreathed.ReducedInvolution
variable {G : Type*} [Group G]

public theorem centralizer_map_mulEquiv (γ : G ≃* G) (y : G) :
    (Subgroup.centralizer {y}).map γ.toMonoidHom = Subgroup.centralizer {γ y} := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg γ h
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply] at h'
  · intro h
    apply γ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, h]

end CFSG.Wreathed.ReducedInvolution

namespace CFSG.ClassicalInvolution.Upgrade

public theorem irreducible_map {K L : Type} [Field K] [Field L] (φ : K ≃+* L) {b c : K}
    (h : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : ∀ s : L, s ^ 2 + φ b * s + φ c ≠ 0 := by
  intro s hs
  apply h (φ.symm s)
  apply φ.injective
  rw [map_add, map_add, map_mul, map_pow, RingEquiv.apply_symm_apply, hs, map_zero]

end CFSG.ClassicalInvolution.Upgrade

namespace CFSG

public theorem _root_.CFSG.GroupTheory.exists_mul_of_mem_sup_of_le_centralizer {G : Type*} [Group G] {H K : Subgroup G}
    (h : H ≤ Subgroup.centralizer (K : Set G)) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  have hn : H ≤ Subgroup.normalizer (K : Set G) :=
    h.trans (Subgroup.centralizer_le_normalizer _)
  have := Subgroup.coe_mul_of_left_le_normalizer_right H K hn
  have hx' : x ∈ ((H ⊔ K : Subgroup G) : Set G) := hx
  rw [this] at hx'
  exact hx'

end CFSG

namespace CFSG.ClassicalInvolution

public theorem isPGroup_zpowers_of_orderOf_eq_two {F : Type*} [Group F] {z : F} (hz : orderOf z = 2) :
    IsPGroup 2 (Subgroup.zpowers z) ∧ Subgroup.zpowers z ≠ ⊥ := by
  refine ⟨IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one]), ?_⟩
  intro h
  have hz1 : z ∈ Subgroup.zpowers z := Subgroup.mem_zpowers z
  rw [h, Subgroup.mem_bot] at hz1
  rw [hz1, orderOf_one] at hz
  exact absurd hz (by norm_num)

end CFSG.ClassicalInvolution

namespace CFSG.QuasithinUnique.Setup.Campbell
open Subgroup
variable {G : Type*} [Group G] {S : Subgroup G} {Y : Subgroup G}

public theorem exists_map_subtype (hY : Y ≤ S) : ∃ A : Subgroup S, A.map S.subtype = Y :=
  ⟨Y.subgroupOf S, Subgroup.map_subgroupOf_eq_of_le hY⟩

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.Quasithin.KleinCore
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.Timmesfeld.Bridge.mem_of_odd_index {L : Subgroup X} [L.Normal] (hL : Odd L.index) {x : X} (hx : x * x = 1) :
    x ∈ L := by
  have h1 : orderOf (QuotientGroup.mk x : X ⧸ L) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_two, ← QuotientGroup.mk_mul, hx, QuotientGroup.mk_one])
  have h2 : orderOf (QuotientGroup.mk x : X ⧸ L) ∣ L.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  have h3 : Odd (orderOf (QuotientGroup.mk x : X ⧸ L)) := Odd.of_dvd_nat hL h2
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h4 | h4
  · exact (QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h4)
  · rw [h4] at h3
    exact absurd h3 (by decide)

end CFSG.Quasithin.KleinCore

namespace CFSG.Quasithin.H13.F45Ru
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

public theorem card_stabilizer_mul_ncard_orbit [Finite G] (x : Ω) :
    Nat.card (MulAction.stabilizer G x) * (MulAction.orbit G x).ncard = Nat.card G := by
  rw [← MulAction.index_stabilizer, Subgroup.card_mul_index]

end CFSG.Quasithin.H13.F45Ru

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155T51

public theorem card_mul_card_le_of_inf_eq_bot {X : Type*} [Group X] [Finite X]
    {H K M : Subgroup X} (hHK : H ⊓ K = ⊥) (hH : H ≤ M) (hK : K ≤ M) :
    Nat.card H * Nat.card K ≤ Nat.card M := by
  let f : ↥H × ↥K → ↥M := fun p => ⟨(p.1 : X) * (p.2 : X), M.mul_mem (hH p.1.2) (hK p.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨h, k⟩ ⟨h', k'⟩ heq
    have heq' : (h : X) * (k : X) = (h' : X) * (k' : X) := congrArg Subtype.val heq
    have hmem : (h' : X)⁻¹ * (h : X) = (k' : X) * (k : X)⁻¹ := by
      calc (h' : X)⁻¹ * (h : X) = (h' : X)⁻¹ * ((h : X) * (k : X)) * (k : X)⁻¹ := by group
        _ = (h' : X)⁻¹ * ((h' : X) * (k' : X)) * (k : X)⁻¹ := by rw [heq']
        _ = (k' : X) * (k : X)⁻¹ := by group
    have hI : (h' : X)⁻¹ * (h : X) ∈ H ⊓ K := by
      refine Subgroup.mem_inf.mpr ⟨H.mul_mem (H.inv_mem h'.2) h.2, ?_⟩
      rw [hmem]
      exact K.mul_mem k'.2 (K.inv_mem k.2)
    rw [hHK, Subgroup.mem_bot] at hI
    have hhh : (h : X) = (h' : X) := (inv_mul_eq_one.mp hI).symm
    have hkk : (k : X) = (k' : X) := by
      rw [hmem] at hI
      exact (mul_inv_eq_one.mp hI).symm
    exact Prod.ext (Subtype.ext hhh) (Subtype.ext hkk)
  have hle := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod] at hle

end CFSG.RankThree.PartTwo.Sec15.Sylow155T51

namespace CFSG.Quasithin.MS93.S59R

public theorem map_conj_le_centralizer {Γ : Type*} [Group Γ] {A B : Subgroup Γ} (g : Γ)
    (hAB : A ≤ Subgroup.centralizer (B : Set Γ)) :
    A.map (MulAut.conj g).toMonoidHom ≤
      Subgroup.centralizer ((B.map (MulAut.conj g).toMonoidHom : Subgroup Γ) : Set Γ) := by
  rw [centralizer_map_mulEquiv_toMonoidHom]
  exact Subgroup.map_mono hAB

end CFSG.Quasithin.MS93.S59R

namespace CFSG.ComponentClassification.OuterAutomorphisms

public theorem congr_conj {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H) (element : G) :
    MulAut.congr equivalence (MulAut.conj element) = MulAut.conj (equivalence element) := by
  apply MulEquiv.ext
  intro member
  change equivalence (element * equivalence.symm member * element⁻¹) =
    equivalence element * member * (equivalence element)⁻¹
  rw [map_mul, map_mul, map_inv, equivalence.apply_symm_apply]

end CFSG.ComponentClassification.OuterAutomorphisms

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma card_setMul_mul_card_inf (A B : Subgroup G) :
    Nat.card ↥((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B) =
      Nat.card ↥A * Nat.card ↥B := by
  have h1 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G)
  have himg : Nat.card ↥((A : Set G).image ((↑) : G → G ⧸ B)) = B.relIndex A := by
    have horb : MulAction.orbit ↥A ((1 : G) : G ⧸ B) =
        (A : Set G).image ((↑) : G → G ⧸ B) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨(a : G), a.2, by simp [Subgroup.smul_def]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, by simp [Subgroup.smul_def]⟩
    have hstab : MulAction.stabilizer ↥A ((1 : G) : G ⧸ B) = B.subgroupOf A := by
      ext a
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      have : (a • ((1 : G) : G ⧸ B)) = ((a : G) : G ⧸ B) := by
        simp [Subgroup.smul_def]
      rw [this, QuotientGroup.eq]
      constructor
      · intro h
        simpa using B.inv_mem h
      · intro h
        simpa using B.inv_mem h
    have := MulAction.index_stabilizer ↥A ((1 : G) : G ⧸ B)
    rw [hstab] at this
    rw [← horb, Nat.card_coe_set_eq, ← this]
    rfl
  have h2 := Subgroup.relIndex_mul_card (H := B) (K := A)
  rw [inf_comm B A] at h2
  rw [h1, himg]
  calc Nat.card ↥B * B.relIndex A * Nat.card ↥(A ⊓ B)
      = Nat.card ↥B * (B.relIndex A * Nat.card ↥(A ⊓ B)) := by ring
    _ = Nat.card ↥A * Nat.card ↥B := by rw [h2]; ring

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.mem_normalizer_centralizer {X : Subgroup G} {g : G}
    (hg : g ∈ normalizer (X : Set G)) : g ∈ normalizer (centralizer (X : Set G) : Set G) := by
  have hX : ∀ x, x ∈ X ↔ g * x * g⁻¹ ∈ X := mem_normalizer_iff.1 hg
  rw [mem_normalizer_iff]
  intro c
  constructor
  · intro hc
    rw [mem_centralizer_iff]
    intro x hx
    have hx' : g⁻¹ * x * g ∈ X := by
      rw [hX]
      have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      rw [e]
      exact hx
    have hcx := mem_centralizer_iff.1 hc _ hx'
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcx]
      _ = g * c * g⁻¹ * x := by group
  · intro hc
    rw [mem_centralizer_iff]
    intro x hx
    have hcx := mem_centralizer_iff.1 hc _ ((hX x).1 hx)
    calc x * c = g⁻¹ * ((g * x * g⁻¹) * (g * c * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * c * g⁻¹) * (g * x * g⁻¹)) * g := by rw [hcx]
      _ = c * x := by group

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem map_conj_mul (H : Subgroup K) (g h : K) :
    (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      H.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen

namespace CFSG.Wreathed.CompatibleFamilies
universe u
variable {G : Type u} [Group G]

public theorem sq_eq_one_of_orderOf {y : G} (hy : orderOf y = 2) : y * y = 1 := by
  rw [← pow_two, ← hy]
  exact pow_orderOf_eq_one y

end CFSG.Wreathed.CompatibleFamilies

namespace CFSG.RankThree.SubgroupLists
open scoped commutatorElement
variable {R : Type*} [Group R] [Finite R]

omit [Finite R] in
public theorem card_eq_card_map_mul_card_inf_ker {G : Type*} [Group G] (φ : R →* G) (H : Subgroup R) :
    Nat.card H = Nat.card (H.map φ) * Nat.card (H ⊓ φ.ker : Subgroup R) := by
  let ψ : H →* G := φ.comp H.subtype
  have hrange : ψ.range = H.map φ := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : Nat.card ψ.ker = Nat.card (H ⊓ φ.ker : Subgroup R) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨((x : H) : R), x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hrange, hker]

end CFSG.RankThree.SubgroupLists

namespace CFSG.GH74.GLS.Stage4.Rest.Mix11cK

public theorem two_ne_zero_of_charP {F : Type} [Field F] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p] :
    (2 : F) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')

end CFSG.GH74.GLS.Stage4.Rest.Mix11cK

namespace CFSG.ComponentClassification.HSFLit.Sec8
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isPGroup_zpowers_of_pow {g : X} {a : ℕ} (h : g ^ 2 ^ a = 1) : IsPGroup 2 (zpowers g) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
  refine ⟨a, Subtype.ext ?_⟩
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

end CFSG.ComponentClassification.HSFLit.Sec8

namespace CFSG.ComponentClassification.HarrisLit.P1

public theorem odd_orderOf_of_pow_three {M : Type*} [Monoid M] {g : M} (h : g ^ 3 = 1) :
    Odd (orderOf g) := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h) with h1 | h1 <;>
    rw [h1] <;> decide

end CFSG.ComponentClassification.HarrisLit.P1

namespace CFSG.CGT.Foote81L6.TStruct
open Subgroup
variable {G : Type*} [Group G]

public theorem card_map_conj (X : Subgroup G) (g : G) :
    Nat.card ↥(X.map (MulAut.conj g).toMonoidHom) = Nat.card X :=
  card_map_of_injective (MulAut.conj g).injective

end CFSG.CGT.Foote81L6.TStruct

namespace CFSG.RankThree.PartTwo.Sec11.SimsR1.Blackburn
open Subgroup
open scoped commutatorElement

public theorem exists_zpowers_eq {P : Type*} [Group P] {C : Subgroup P} (hC : IsCyclic C) :
    ∃ c : P, C = zpowers c := by
  obtain ⟨g, hg⟩ := hC.exists_generator
  refine ⟨g, le_antisymm (fun y hy => ?_) (zpowers_le.2 g.2)⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hg ⟨y, hy⟩)
  exact mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.RankThree.PartTwo.Sec11.SimsR1.Blackburn

namespace CFSG.LocalAnalysis.GLTheoremA.S172C.Rank

public theorem vec_add_self (F : Type*) [Field F] [CharP F 2] {V : Type*} [AddCommGroup V]
    [Module F V] (w : V) : w + w = 0 := by
  rw [← two_smul F w, CharTwo.two_eq_zero, zero_smul]

end CFSG.LocalAnalysis.GLTheoremA.S172C.Rank

namespace CFSG.OddStandard.AltStdSec.SwapPartner

public theorem isCyclic_of_card_le_three {H : Type*} [Group H] [Finite H]
    (h : Nat.card H ≤ 3) : IsCyclic H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
    have hpos : 0 < Nat.card H := Nat.card_pos_iff.mpr ⟨⟨(1 : H)⟩, inferInstance⟩
    omega
  rcases hcases with h1 | h2 | h3
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact isCyclic_of_subsingleton
  · exact isCyclic_of_prime_card (p := 2) h2
  · exact isCyclic_of_prime_card (p := 3) h3

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.StandardType.GGRootNorm
open scoped commutatorElement
variable {K : Type*} {K' : Type*} [Group K] [Group K']

public theorem map_map_symm (e : K ≃* K') (M : Subgroup K') :
    (M.map e.symm.toMonoidHom).map e.toMonoidHom = M := by
  simp [Subgroup.map_map]

end CFSG.StandardType.GGRootNorm

namespace CFSG.ABGTheoremB.TotallyInverted.Inputs

public theorem _root_.CFSG.GH74.GLS.IVK.orderOf_mul_of_commute {M : Type*} [Group M] {u v : M} (hu : orderOf u = 2)
    (hv : orderOf v = 2) (huv : u * v = v * u) (hne : u ≠ v) : orderOf (u * v) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu2 : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
  have hv2 : v ^ 2 = 1 := hv ▸ pow_orderOf_eq_one v
  rw [orderOf_eq_prime_iff]
  refine ⟨by rw [Commute.mul_pow huv, hu2, hv2, one_mul], fun h => hne ?_⟩
  rw [eq_inv_of_mul_eq_one_left h, inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hv2)]

end CFSG.ABGTheoremB.TotallyInverted.Inputs

namespace CFSG.AGLEmbedding.L34Squeeze
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem eq_one_of_pow_odd [Finite G] {A : Subgroup G} (hA : IsPGroup 2 A) {d : G} (hd : d ∈ A)
    {n : ℕ} (hn : Odd n) (hdn : d ^ n = 1) : d = 1 := by
  obtain ⟨k, hk⟩ := hA ⟨d, hd⟩
  have hk' : d ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have h1 : orderOf d ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk'
  have h2 : orderOf d ∣ n := orderOf_dvd_of_pow_eq_one hdn
  have hcop : Nat.Coprime (2 ^ k) n := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hn)
  have h3 : orderOf d ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

end CFSG.AGLEmbedding.L34Squeeze

namespace CFSG.ComponentClassification.AschbacherTheorem5.DeltaGlobal
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_of_inf_eq_bot {M X : Subgroup G} (hX : X ≤ Subgroup.normalizer (M : Set G))
    (h : M ⊓ X = ⊥) : Nat.card (M ⊔ X : Subgroup G) = Nat.card M * Nat.card X := by
  have h1 := Subgroup.relIndex_mul_card M (M ⊔ X)
  rw [inf_eq_left.mpr le_sup_left, zb_relIndex_sup hX] at h1
  have h2 := Subgroup.relIndex_mul_card M X
  rw [h, Subgroup.card_bot, mul_one] at h2
  rw [← h1, h2, mul_comm]

end CFSG.ComponentClassification.AschbacherTheorem5.DeltaGlobal

namespace CFSG.RankThree.PartTwo.KFacts.KP7
open scoped commutatorElement
variable {p : ℕ} {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem mem_smul_sylow_iff {G : Type*} [Group G] {p : ℕ} (x : G) (U : Sylow p G) (g : G) :
    g ∈ ((x • U : Sylow p G) : Subgroup G) ↔ x⁻¹ * g * x ∈ (U : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

end CFSG.RankThree.PartTwo.KFacts.KP7

namespace CFSG.RankThree.PartTwo.Sec21.Item224Res5Proof

public theorem exists_odd_lift {L : Type*} [Group L] [Finite L] (Θ : Subgroup L) [Θ.Normal]
    (x : L ⧸ Θ) (hx : Odd (orderOf x)) : ∃ y : L, (y : L ⧸ Θ) = x ∧ Odd (orderOf y) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos y).ne'
  have hcop : (2 ^ a).Coprime (orderOf (QuotientGroup.mk y : L ⧸ Θ)) :=
    Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hx)
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(y ^ 2 ^ a) ^ k, ?_, ?_⟩
  · rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow]
    exact hk
  · have h1 : (y ^ 2 ^ a) ^ b = 1 := by rw [← pow_mul, ← hab, pow_orderOf_eq_one]
    exact Odd.of_dvd_nat hb ((orderOf_pow_dvd k).trans (orderOf_dvd_of_pow_eq_one h1))

end CFSG.RankThree.PartTwo.Sec21.Item224Res5Proof

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem exists_mul_of_mem_sup {A B : Subgroup G}
    (hB : B ≤ Subgroup.normalizer (A : Set G)) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have hx' : x ∈ ((A ⊔ B : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left A B hB] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  exact ⟨a, ha, b, hb, rfl⟩

end CFSG.ABGTheoremB

namespace CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.CommutingOrderThreeTriple

public theorem nf_mul {L : Type} [Group L] {a b c : L} (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) (i j k i' j' k' : ℤ) :
    (a ^ i * b ^ j * c ^ k) * (a ^ i' * b ^ j' * c ^ k') =
      a ^ (i + i') * b ^ (j + j') * c ^ (k + k') := by
  have s1 : c ^ k * a ^ i' = a ^ i' * c ^ k := (hac.symm.zpow_zpow k i').eq
  have s2 : b ^ j * a ^ i' = a ^ i' * b ^ j := (hab.symm.zpow_zpow j i').eq
  have s3 : c ^ k * b ^ j' = b ^ j' * c ^ k := (hbc.symm.zpow_zpow k j').eq
  have t1 : ∀ z : L, c ^ k * (a ^ i' * z) = a ^ i' * (c ^ k * z) := fun z => by
    rw [← mul_assoc, s1, mul_assoc]
  have t2 : ∀ z : L, b ^ j * (a ^ i' * z) = a ^ i' * (b ^ j * z) := fun z => by
    rw [← mul_assoc, s2, mul_assoc]
  have t3 : ∀ z : L, c ^ k * (b ^ j' * z) = b ^ j' * (c ^ k * z) := fun z => by
    rw [← mul_assoc, s3, mul_assoc]
  rw [show (a ^ i * b ^ j * c ^ k) * (a ^ i' * b ^ j' * c ^ k') =
      a ^ i * (b ^ j * (c ^ k * (a ^ i' * (b ^ j' * c ^ k')))) by simp only [mul_assoc]]
  rw [t1, t2, t3, zpow_add, zpow_add, zpow_add]
  simp only [mul_assoc]

end CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.CommutingOrderThreeTriple

namespace CFSG.AGLEmbeddingD2.CentralExt
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem commute_of_mem_closure_pair {x y : G} (hxy : x * y = y * x) {a b : G}
    (ha : a ∈ Subgroup.closure ({x, y} : Set G)) (hb : b ∈ Subgroup.closure ({x, y} : Set G)) :
    a * b = b * a := by
  have h1 : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({x, y} : Set G) := by
    rw [Subgroup.closure_le]
    rintro s (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] <;>
      rintro t (rfl | rfl)
    · rfl
    · exact hxy.symm
    · exact hxy
    · rfl
  have h2 : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.closure_le]
    rintro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro t rfl
    exact (Subgroup.mem_centralizer_iff.mp (h1 ha) s hs).symm
  exact Subgroup.mem_centralizer_iff.mp (h2 hb) a rfl

end CFSG.AGLEmbeddingD2.CentralExt

namespace CFSG.LocalAnalysis.GLTheoremA.S267.HqRank

public theorem not_dvd_of_dvd_four {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hm : m ∣ 4) :
    ¬ q ∣ m := fun h => by
  have h4 : q ∣ 2 ^ 2 := h.trans (by simpa using hm)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h4))

end CFSG.LocalAnalysis.GLTheoremA.S267.HqRank

namespace CFSG.Quasithin
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Monster.GMS.exists_conj_mem_sylow_two [Finite G] (P : Sylow 2 G) {u : G} (hu : orderOf u = 2) :
    ∃ g : G, g * u * g⁻¹ ∈ (P : Subgroup G) := by
  have hp : IsPGroup 2 (Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hu, pow_one])
  obtain ⟨T₁, hT₁⟩ := hp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G T₁ P
  refine ⟨g, ?_⟩
  have hu1 : u ∈ (T₁ : Subgroup G) := hT₁ (Subgroup.mem_zpowers u)
  have h1 : MulAut.conj g • u ∈ MulAut.conj g • (T₁ : Subgroup G) :=
    Subgroup.smul_mem_pointwise_smul u (MulAut.conj g) _ hu1
  have h2 : (↑(g • T₁) : Subgroup G) = MulAut.conj g • (T₁ : Subgroup G) := rfl
  rw [hg] at h2
  rw [h2]
  simpa [MulAut.smul_def] using h1

end CFSG.Quasithin

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.exists_mem_normalizer_of_lt_pGroup {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    (hQ : IsPGroup p Q) (hPQ : P < Q) :
    ∃ x ∈ Q, x ∉ P ∧ x ∈ normalizer (P : Set G) := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hlt : P.subgroupOf Q < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hPQ.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : Q) ∈ P.subgroupOf Q := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyP⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := Q) _ hlt)
  refine ⟨y, y.2, fun h => hyP (mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (normalizer (P : Set G)).subgroupOf Q := by
    rw [subgroupOf_normalizer_eq hPQ.le]
    exact hyN
  exact mem_subgroupOf.mp hy

end CFSG

namespace CFSG.ComponentClassification.GMS78
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem conj_mul_self_eq_one (h x : G) (hx : x * x = 1) :
    (h⁻¹ * x * h) * (h⁻¹ * x * h) = 1 := by
  calc (h⁻¹ * x * h) * (h⁻¹ * x * h) = h⁻¹ * (x * x) * h := by group
    _ = 1 := by rw [hx, mul_one, inv_mul_cancel]

end CFSG.ComponentClassification.GMS78

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KF2025
open Subgroup
open scoped commutatorElement

public theorem isPGroup_zpowers_of_pow_eq_one {G : Type*} [Group G] {g : G} {p : ℕ} (h : g ^ p = 1) :
    IsPGroup p (zpowers g) := by
  intro x
  obtain ⟨n, hn⟩ := x.2
  refine ⟨1, ?_⟩
  apply Subtype.ext
  rw [Subgroup.coe_pow, pow_one, Subgroup.coe_one, ← hn, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, h, one_zpow]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KF2025

namespace CFSG.GH74.Uniqueness
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.GH74.GLS.LU.Local.Five.exists_mem_normalizer_of_lt {p : ℕ} [Fact p.Prime] {P H : Subgroup X}
    (hP : IsPGroup p P) (hHP : H ≤ P) (hne : H ≠ P) :
    ∃ g ∈ P, g ∉ H ∧ g ∈ normalizer (H : Set X) := by
  have : Group.IsNilpotent ↥P := hP.isNilpotent
  have hnc : NormalizerCondition ↥P := Group.normalizerCondition_of_isNilpotent
  have hlt : H.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hne (le_antisymm hHP htop)
  obtain ⟨g, hg1, hg2⟩ := exists_mem_notMem_of_lt (hnc _ hlt)
  refine ⟨g.1, g.2, hg2, ?_⟩
  have h2 : g ∈ (normalizer (H : Set X)).subgroupOf P := by
    rw [Subgroup.subgroupOf_normalizer_eq hHP]
    exact hg1
  exact h2

end CFSG.GH74.Uniqueness

namespace CFSG.Quasithin.MS93.S512L
open CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem relIndex_ne_zero_of_finite (H K : Subgroup Γ) [Finite ↥K] : H.relIndex K ≠ 0 := by
  rw [Subgroup.relIndex]
  exact Subgroup.index_ne_zero_of_finite

end CFSG.Quasithin.MS93.S512L

namespace CFSG.LargeExtraspecial.S14
open Subgroup
open scoped commutatorElement

public theorem conj_mem_commutator {X : Type*} [Group X] {N F : Subgroup X} {r : X}
    (hN : ∀ n ∈ N, r * n * r⁻¹ ∈ N) (hF : ∀ f ∈ F, r * f * r⁻¹ ∈ F) {d : X}
    (hd : d ∈ ⁅N, F⁆) : r * d * r⁻¹ ∈ ⁅N, F⁆ := by
  have e1 : N.map (MulAut.conj r).toMonoidHom ≤ N :=
    map_le_iff_le_comap.mpr fun n hn => hN n hn
  have e2 : F.map (MulAut.conj r).toMonoidHom ≤ F :=
    map_le_iff_le_comap.mpr fun f hf => hF f hf
  have h1 : (⁅N, F⁆).map (MulAut.conj r).toMonoidHom ≤ ⁅N, F⁆ := by
    rw [map_commutator]
    exact commutator_mono e1 e2
  exact h1 ⟨d, hd, rfl⟩

end CFSG.LargeExtraspecial.S14

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem conj_pow_eq_of_conj_eq {g b : X} (h : g * b * g⁻¹ = b) (k : ℕ) :
    g * b ^ k * g⁻¹ = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc g * b ^ (k + 1) * g⁻¹ = (g * b ^ k * g⁻¹) * (g * b * g⁻¹) := by group
        _ = b ^ k * b := by rw [ih, h]
        _ = b ^ (k + 1) := by rw [pow_succ]

end CFSG.LocalAnalysis.RankThreeUC.AGL81C

namespace CFSG.Quasithin.F7
variable {G : Type*} [Group G]

public theorem commutator_le_inf_of_normalizes {A B : Subgroup G}
    (hA : A ≤ Subgroup.normalizer (B : Set G)) (hB : B ≤ Subgroup.normalizer (A : Set G)) :
    ⁅A, B⁆ ≤ A ⊓ B := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  refine ⟨?_, ?_⟩
  · have h1 : b * a⁻¹ * b⁻¹ ∈ A := by
      have := (Subgroup.mem_normalizer_iff.mp (hB hb)) a⁻¹
      exact this.mp (A.inv_mem ha)
    rw [commutatorElement_def]
    simpa [mul_assoc] using A.mul_mem ha h1
  · have h1 : a * b * a⁻¹ ∈ B := by
      have := (Subgroup.mem_normalizer_iff.mp (hA ha)) b
      exact this.mp hb
    rw [commutatorElement_def]
    exact B.mul_mem h1 (B.inv_mem hb)

end CFSG.Quasithin.F7

namespace CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail

public theorem sign_eq_neg_one_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (h2 : σ ^ 2 = 1) (hfix : ∀ x, σ x ≠ x) {m : ℕ}
    (hcard : Fintype.card α = 2 * m) (hm : Odd m) : Equiv.Perm.sign σ = -1 := by
  rw [Equiv.Perm.sign_of_pow_two_eq_one h2]
  have h0 : Fintype.card (Function.fixedPoints σ) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => hfix x.1 x.2⟩
  rw [h0, Nat.sub_zero, hcard, Nat.mul_div_cancel_left m two_pos]
  exact hm.neg_one_pow

end CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail

namespace CFSG.OddStandard.SmallF3.Omega
open scoped commutatorElement
variable {G : Type} [Group G]

public lemma commutatorElement_mul_left_central {x b z : G} (hbz : b * z = z * b) :
    ⁅x * b, z⁆ = ⁅x, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul x b z]
  have h1 : ⁅b, z⁆ = 1 := by
    rw [commutatorElement_def, hbz]
    group
  rw [h1]
  group

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.MS93.S46.X3.le_normalizer_of_le_centralizer {X R : Subgroup G}
    (h : R ≤ Subgroup.centralizer (X : Set G)) : X ≤ Subgroup.normalizer (R : Set G) := by
  intro x hx
  refine r5e_mem_normalizer_of_conj (fun y hy => ?_) (fun y hy => ?_)
  · have e : x * y = y * x := Subgroup.mem_centralizer_iff.mp (h hy) x hx
    have : x * y * x⁻¹ = y := by rw [e, mul_inv_cancel_right]
    rw [this]; exact hy
  · have e : x⁻¹ * y = y * x⁻¹ := Subgroup.mem_centralizer_iff.mp (h hy) x⁻¹ (X.inv_mem hx)
    have : x⁻¹ * y * x = y := by rw [e, inv_mul_cancel_right]
    rw [this]; exact hy

end CFSG.Quasithin

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H301.card_map_mulEquiv {A B : Type} [Group A] [Group B] (f : A ≃* B) (U : Subgroup A) :
    Nat.card ↥(U.map f.toMonoidHom) = Nat.card ↥U :=
  (Nat.card_congr (U.equivMapOfInjective f.toMonoidHom f.injective).toEquiv).symm

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.RankTwoUniq.K1Red
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

public theorem exists_conj_le_sylow (P : Sylow p G) {H S : Subgroup G} (hPH : (P : Subgroup G) ≤ H)
    (hSH : S ≤ H) (hS : IsPGroup p S) :
    ∃ h ∈ H, S.map (MulAut.conj h).toMonoidHom ≤ P := by
  obtain ⟨T, hT⟩ := (hS.comap_subtype (K := H)).exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H T (P.subtype hPH)
  refine ⟨h, h.2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (⟨s, hSH hs⟩ : H) ∈ (T : Subgroup H) := hT hs
  have hmem := Subgroup.smul_mem_pointwise_smul (⟨s, hSH hs⟩ : H) (MulAut.conj h) _ hs'
  rw [← Sylow.coe_subgroup_smul, hh] at hmem
  exact hmem

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.RankTwoUniq.K1Red

namespace CFSG.GH72.G5a
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

public theorem eq_of_inf_normalizer_le {P Q : Subgroup G} (hQ : IsPGroup p Q) (hPQ : P ≤ Q)
    (h : Q ⊓ normalizer (P : Set G) ≤ P) : P = Q := by
  by_contra hne
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hU : P.subgroupOf Q < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [subgroupOf_eq_top] at htop
    exact hne (le_antisymm hPQ htop)
  obtain ⟨y, hy, hyU⟩ := _root_.exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hU)
  rw [← subgroupOf_normalizer_eq hPQ, mem_subgroupOf] at hy
  exact hyU (mem_subgroupOf.mpr (h ⟨y.2, hy⟩))

end CFSG.GH72.G5a

namespace CFSG.Quasithin.H13.KG22
variable {G : Type*} {X : Type*} [Group G] [Group X]

public theorem isCyclic_map (f : G →* X) {Y : Subgroup G} (hY : IsCyclic ↥Y) : IsCyclic ↥(Y.map f) :=
  isCyclic_of_surjective (f.subgroupMap Y) (f.subgroupMap_surjective Y)

end CFSG.Quasithin.H13.KG22

namespace CFSG.Quasithin.H13.Ch4.G443J4
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_zpowers {z : G} (hz : z ≠ 1) (hz2 : z ^ 2 = 1) :
    IsPGroup 2 ↥(Subgroup.zpowers z) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, orderOf_eq_prime hz2 hz, pow_one])

end CFSG.Quasithin.H13.Ch4.G443J4

namespace CFSG.AGLEmbeddingD2.Tits.GN516.Indep
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem isSolvable_sup_of_le_normalizer {A B : Subgroup G} (hA : Group.IsSolvable ↥A)
    (hB : Group.IsSolvable ↥B) (hBA : B ≤ Subgroup.normalizer (A : Set G)) :
    Group.IsSolvable ↥(A ⊔ B) := by
  set Λ : Subgroup G := A ⊔ B
  have hAΛ : A ≤ Λ := le_sup_left
  have hBΛ : B ≤ Λ := le_sup_right
  have hUN : Λ ≤ Subgroup.normalizer (A : Set G) := sup_le Subgroup.le_normalizer hBA
  have hN' : (A.subgroupOf Λ).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hAΛ).2 hUN
  have hmul : ∀ g ∈ Λ, ∃ u ∈ A, ∃ l ∈ B, g = u * l := by
    intro g hg
    have : g ∈ ((A : Set G) * (B : Set G)) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A B hBA]
      exact hg
    obtain ⟨u, hu, l, hl, rfl⟩ := this
    exact ⟨u, hu, l, hl, rfl⟩
  let ι : ↥B →* ↥Λ ⧸ A.subgroupOf Λ :=
    (QuotientGroup.mk' (A.subgroupOf Λ)).comp (Subgroup.inclusion hBΛ)
  have hι : Function.Surjective ι := by
    intro s
    induction s using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨u, hu, l, hl, hg⟩ := hmul g.1 g.2
      refine ⟨⟨l, hl⟩, ?_⟩
      have hg' : g = ⟨u, hAΛ hu⟩ * ⟨l, hBΛ hl⟩ := Subtype.ext hg
      show QuotientGroup.mk (⟨l, hBΛ hl⟩ : ↥Λ) = QuotientGroup.mk g
      rw [hg', QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff (⟨u, hAΛ hu⟩ : ↥Λ)).2 (Subgroup.mem_subgroupOf.2 hu), one_mul]
  have h1 : Group.IsSolvable ↥(A.subgroupOf Λ) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe hAΛ).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hAΛ).injective
  have h2 : Group.IsSolvable (↥Λ ⧸ A.subgroupOf Λ) := Group.isSolvable_of_surjective hι
  exact Group.isSolvable_of_ker_le_range (A.subgroupOf Λ).subtype
    (QuotientGroup.mk' (A.subgroupOf Λ))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end CFSG.AGLEmbeddingD2.Tits.GN516.Indep

namespace CFSG

open scoped commutatorElement in
open Subgroup in
public theorem commutator_mem_of_mem {G : Type*} [Group G] (Γ : Subgroup G) {g h : G} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    ⁅g, h⁆ ∈ Γ := by
  rw [commutatorElement_def]
  exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hh) (Γ.inv_mem hg)) (Γ.inv_mem hh)

end CFSG

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7L710

public theorem centralizer_normal_of_normal {Q : Type} [Group Q] (N : Subgroup Q) [N.Normal] :
    (Subgroup.centralizer (N : Set Q)).Normal := by
  refine ⟨fun c hc g n hn => ?_⟩
  have hn' : g⁻¹ * n * g ∈ N := by
    simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem n hn g⁻¹
  have := Subgroup.mem_centralizer_iff.1 hc _ hn'
  calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [this]
    _ = g * c * g⁻¹ * n := by group

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7L710

namespace CFSG.Quasithin.H13.NQCore.U3O

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.Item1133Proof.commute_of_mem_zpowers {X : Type*} [Group X] {g x y : X} (hx : g * x = x * g)
    (hy : y ∈ Subgroup.zpowers x) : g * y = y * g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact ((show Commute g x from hx).zpow_right k).eq

end CFSG.Quasithin.H13.NQCore.U3O

namespace CFSG

public theorem _root_.CFSG.GroupTheory.WeirSylow.units_pow_card_sub_one {F : Type} [Field F] [Finite F] (x : Fˣ) : x ^ (Nat.card F - 1) = 1 := by
  have h := pow_card_eq_one' (G := Fˣ) (x := x)
  rwa [Nat.card_units] at h

end CFSG

namespace CFSG.RankThree.PartTwo.Sec4.Census
variable {T : Type*} [Group T]

public theorem pow_val_add_of_pow_eq_one {n : ℕ} [NeZero n] {x : T} (hx : x ^ n = 1)
    (i j : ZMod n) : x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

end CFSG.RankThree.PartTwo.Sec4.Census

namespace CFSG.Sporadic.FischerOddCore

public theorem isSolvable_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : Group.IsSolvable B) : Group.IsSolvable A :=
  Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

end CFSG.Sporadic.FischerOddCore

namespace CFSG.GH74.GLS.Stage4.Q9
variable {G : Type*} [Group G]

public theorem ne_one_of_orderOf_eq_two {z : G} (hz : orderOf z = 2) : z ≠ 1 := by
  rintro rfl
  simp at hz

end CFSG.GH74.GLS.Stage4.Q9

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.Solomon75.isPGroup_two_of_sq {B : Subgroup G} (hsq : ∀ b ∈ B, b ^ 2 = 1) : IsPGroup 2 B :=
  fun b => ⟨1, Subtype.ext (by simpa using hsq _ b.2)⟩

end CFSG

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem inv_mul_mem_normalizer_of_map_conj_eq {A : Subgroup G} {a g : G}
    (he : A.map (MulAut.conj g).toMonoidHom = A.map (MulAut.conj a).toMonoidHom) :
    a⁻¹ * g ∈ Subgroup.normalizer (A : Set G) := by
  have h1 : A.map (MulAut.conj (a⁻¹ * g)).toMonoidHom = A := by
    rw [RankThreeEvenClassification.Helpers.subgroup_map_conj_mul, he]
    exact StandardType.ggQ2s08t1c_map_conj_map_conj_inv A a
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h1

end CFSG.AGLEmbedding

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec19.SolEven.isPGroup_two_of_forall {K : Subgroup G} (h : ∀ c ∈ K, ∃ k : ℕ, c ^ 2 ^ k = 1) :
    IsPGroup 2 K := by
  intro c
  obtain ⟨k, hk⟩ := h c c.2
  refine ⟨k, ?_⟩
  apply Subtype.ext
  simpa using hk

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KBlk
open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {p : ℕ}

omit [Finite Y] in
public theorem isPGroup_zpowers {σ : MulAut Y} (hσ : σ ^ p = 1) : IsPGroup p (zpowers σ) := by
  intro g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
  refine ⟨1, Subtype.ext ?_⟩
  show (g : MulAut Y) ^ p ^ 1 = 1
  rw [pow_one, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ, one_zpow]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KBlk

namespace CFSG.OddStandard.AltStdSmall4.G2
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_mem_normalizer_not_mem {X S : Subgroup G} (hS : IsPGroup 2 S)
    (hXS : X ≤ S) (hlt : Nat.card X < Nat.card S) :
    ∃ y ∈ S, y ∈ normalizer (X : Set G) ∧ y ∉ X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent S := hS.isNilpotent
  have hlt' : X.subgroupOf S < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have hSX : S ≤ X := fun s hs => by
      have : (⟨s, hs⟩ : S) ∈ X.subgroupOf S := by
        rw [htop]
        trivial
      exact this
    have := Subgroup.card_le_of_le hSX
    omega
  obtain ⟨⟨y, hyS⟩, hyN, hyX⟩ := _root_.exists_mem_notMem_of_lt
    (Group.normalizerCondition_of_isNilpotent (X.subgroupOf S) hlt')
  refine ⟨y, hyS, mem_normalizer_iff.2 fun h => ⟨fun hh => ?_, fun hh => ?_⟩, fun h => hyX h⟩
  · exact (mem_normalizer_iff.1 hyN ⟨h, hXS hh⟩).1 hh
  · have hhS : h ∈ S := by
      rw [show h = y⁻¹ * (y * h * y⁻¹) * y by group]
      exact S.mul_mem (S.mul_mem (S.inv_mem hyS) (hXS hh)) hyS
    exact (mem_normalizer_iff.1 hyN ⟨h, hhS⟩).2 hh

end CFSG.OddStandard.AltStdSmall4.G2

namespace CFSG.RankThree.Co2

public theorem exists_sylow_eq_of_normalizer_le {C : Type*} [Group C] [Finite C] {p : ℕ} [Fact p.Prime]
    {T : Subgroup C} (hT : IsPGroup p T) (hN : Subgroup.normalizer (T : Set C) ≤ T) :
    ∃ P : Sylow p C, (P : Subgroup C) = T := by
  obtain ⟨P, hP⟩ := hT.exists_le_sylow
  refine ⟨P, ?_⟩
  by_contra hne
  have hlt : T.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hne
    apply le_antisymm _ hP
    intro x hx
    have : (⟨x, hx⟩ : P) ∈ T.subgroupOf P := by rw [htop]; exact Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.1 this
  have hnil : Group.IsNilpotent P := P.isPGroup.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := P)
  obtain ⟨x, hxN, hxT⟩ := exists_mem_notMem_of_lt (hnc _ hlt)
  apply hxT
  rw [Subgroup.mem_subgroupOf]
  apply hN
  rw [Subgroup.mem_normalizer_iff]
  intro w
  constructor
  · intro hw
    have hwP : w ∈ (P : Subgroup C) := hP hw
    have := (Subgroup.mem_normalizer_iff.1 hxN ⟨w, hwP⟩).1 (Subgroup.mem_subgroupOf.2 hw)
    exact Subgroup.mem_subgroupOf.1 this
  · intro hw
    have hwP : (x : C) * w * (x : C)⁻¹ ∈ (P : Subgroup C) := hP hw
    have hw' : w ∈ (P : Subgroup C) := by
      have := (P : Subgroup C).mul_mem
        ((P : Subgroup C).mul_mem ((P : Subgroup C).inv_mem x.2) hwP) x.2
      simpa [mul_assoc] using this
    have := (Subgroup.mem_normalizer_iff.1 hxN ⟨w, hw'⟩).2 (Subgroup.mem_subgroupOf.2 hw)
    exact Subgroup.mem_subgroupOf.1 this

end CFSG.RankThree.Co2

namespace CFSG.LargeExtraspecial.S4
open Subgroup

public theorem exists_mem_normalizer_not_mem_of_lt {X : Type*} [Group X] [Finite X] {p : ℕ}
    [Fact p.Prime] {P S₀ : Subgroup X} (hP : IsPGroup p P) (hlt : S₀ < P) :
    ∃ x ∈ P, x ∉ S₀ ∧ x ∈ normalizer (S₀ : Set X) := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt' : S₀.subgroupOf P < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hlt.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : P) ∈ S₀.subgroupOf P := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyP⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := P) _ hlt')
  refine ⟨y, y.2, fun h => hyP (mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (normalizer (S₀ : Set X)).subgroupOf P := by
    rw [subgroupOf_normalizer_eq hlt.le]
    exact hyN
  exact mem_subgroupOf.mp hy

end CFSG.LargeExtraspecial.S4

namespace CFSG.CGT.Hall82.Setting
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_zpowers_of_commute {a b : G} (h : a * b = b * a) :
    a ∈ Subgroup.normalizer (Subgroup.zpowers b : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  simp only [MulAut.conj_apply, _root_.MonoidHom.coe_ofClass]
  rw [show a * b * a⁻¹ = b from by rw [h]; group]

end CFSG.CGT.Hall82.Setting

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.Harada75.eq_one_or_eq_of_card_two [Finite G] {K : Subgroup G} (hK : Nat.card K = 2) {g : G}
    (hg : g ∈ K) (hg1 : g ≠ 1) : ∀ x ∈ K, x = 1 ∨ x = g := by
  have hcard : (K : Set G).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hK
  have hsub : ({1, g} : Set G) ⊆ (K : Set G) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]
      exact K.one_mem
    · rw [Set.mem_singleton_iff.mp h]
      exact hg
  have heq : ({1, g} : Set G) = (K : Set G) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair (Ne.symm hg1)])
  intro x hx
  have hx' : x ∈ ({1, g} : Set G) := by
    rw [heq]
    exact hx
  rcases Set.mem_insert_iff.mp hx' with h | h
  · exact Or.inl h
  · exact Or.inr (Set.mem_singleton_iff.mp h)

end CFSG

namespace CFSG.StandardType.LinearFieldFix
open scoped commutatorElement

public theorem commutator_mul_central_left {G : Type*} [Group G] {g h c : G}
    (hc : c ∈ Subgroup.center G) : ⁅c * g, h⁆ = ⁅g, h⁆ := by
  have hcg : c * g = g * c := (Subgroup.mem_center_iff.mp hc g).symm
  have h1 : ⁅c, h⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc h).symm
  rw [hcg, commutatorElement_mul_left_eq_conj_mul, h1, mul_one]
  simp

end CFSG.StandardType.LinearFieldFix

namespace CFSG.StandardType.LinearFieldFix
open scoped commutatorElement

public theorem commutator_mul_central_right {G : Type*} [Group G] {g h c : G}
    (hc : c ∈ Subgroup.center G) : ⁅g, c * h⁆ = ⁅g, h⁆ := by
  have hch : c * h = h * c := (Subgroup.mem_center_iff.mp hc h).symm
  have h1 : ⁅g, c⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc g)
  rw [hch, commutatorElement_mul_right_eq_mul_conj, h1, mul_one]
  simp

end CFSG.StandardType.LinearFieldFix

namespace CFSG.KC.OrbGroup
open Subgroup
variable {X : Type*} [Group X] [Finite X]

public theorem card_centralizer_of_isConj {a b : X} (h : IsConj a b) :
    Nat.card (centralizer ({a} : Set X)) = Nat.card (centralizer ({b} : Set X)) := by
  have ha := Subgroup.index_mul_card (centralizer ({a} : Set X))
  have hb := Subgroup.index_mul_card (centralizer ({b} : Set X))
  have e : (centralizer ({a} : Set X)).index = (centralizer ({b} : Set X)).index := by
    rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard,
      h.conjugatesOf_eq]
  have hpos : 0 < (centralizer ({b} : Set X)).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [e] at ha
  exact Nat.eq_of_mul_eq_mul_left hpos (ha.trans hb.symm)

end CFSG.KC.OrbGroup

namespace CFSG

public theorem _root_.CFSG.CGT.T75JM.exists_ne_one_of_one_lt_card {G : Type*} [Group G] {E : Subgroup G} (h : 1 < Nat.card E) :
    ∃ φ ∈ E, φ ≠ 1 := by
  by_contra hc
  push Not at hc
  have hE : E = ⊥ := (Subgroup.eq_bot_iff_forall E).2 hc
  rw [hE, Subgroup.card_bot] at h
  exact lt_irrefl 1 h

end CFSG

namespace CFSG.OddStandard.ChengHeld
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_mem_normalizer_of_lt {X T : Subgroup G} (hT : IsPGroup 2 T) (hXT : X ≤ T)
    (hne : X ≠ T) : ∃ g ∈ T, g ∈ normalizer (X : Set G) ∧ g ∉ X := by
  have hI : X.subgroupOf T < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne (le_antisymm hXT fun x hx => ?_)
    have hx' : (⟨x, hx⟩ : T) ∈ X.subgroupOf T := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp hx'
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnc : NormalizerCondition T := Group.normalizerCondition_of_isNilpotent (G := T)
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt (hnc _ hI)
  have hgN : (x : G) ∈ normalizer (X : Set G) := by
    have hxsub : x ∈ (normalizer (X : Set G)).subgroupOf T := by
      rw [subgroupOf_normalizer_eq hXT]
      exact hxN
    exact mem_subgroupOf.mp hxsub
  exact ⟨x, x.2, hgN, fun hx => hxnot (mem_subgroupOf.mpr hx)⟩

end CFSG.OddStandard.ChengHeld

namespace CFSG.LocalAnalysis.ComponentInitial.OddQuadraticFive.FullCoset

public theorem card_comap_eq {G G' : Type*} [Group G] [Group G'] (f : G →* G') {H : Subgroup G'}
    (hH : H ≤ f.range) : Nat.card (H.comap f) = Nat.card f.ker * Nat.card H := by
  let g : H.comap f →* H := (f.comp (H.comap f).subtype).codRestrict H fun x => x.2
  have hg : Function.Surjective g := fun h => by
    obtain ⟨x, hx⟩ := hH h.2
    exact ⟨⟨x, by rw [Subgroup.mem_comap, hx]; exact h.2⟩, Subtype.ext hx⟩
  have hker : Nat.card g.ker = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, by
          have h := congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
          exact MonoidHom.mem_ker.mpr h⟩
        invFun := fun y => ⟨⟨y.1, by
          rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp y.2]; exact H.one_mem⟩, by
          rw [MonoidHom.mem_ker]
          exact Subtype.ext (MonoidHom.mem_ker.mp y.2)⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg).toEquiv, hker, mul_comm]

end CFSG.LocalAnalysis.ComponentInitial.OddQuadraticFive.FullCoset

namespace CFSG.Quasithin.H13.L32A
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem exists_ne_one_mem_center [Finite G] {T N : Subgroup G} (hT : IsPGroup 2 T) (hNT : N ≤ T)
    (hTN : T ≤ Subgroup.normalizer (N : Set G)) (hN : N ≠ ⊥) :
    ∃ w ∈ N, w ≠ 1 ∧ ∀ t ∈ T, t * w = w * t := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (N.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hTN
  have hne : N.subgroupOf T ≠ ⊥ := by
    intro h
    apply hN
    rw [← Subgroup.map_subgroupOf_eq_of_le hNT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  refine ⟨y, hy.1, fun h1 => hy1 (Subtype.ext (Subtype.ext h1)), fun t ht => ?_⟩
  exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩) :)

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin.H13

public theorem normal_zpowers_of_central {A : Type} [Group A] (r : A) (hrc : ∀ a : A, a * r = r * a) :
    (Subgroup.zpowers r).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hgk : g * r ^ k * g⁻¹ = r ^ k := by
    rw [(Commute.zpow_right (show Commute g r from hrc g) k).eq, mul_inv_cancel_right]
  rw [hgk]
  exact hn

end CFSG.Quasithin.H13

namespace CFSG.GroupTheory.AltCore
open Equiv
open Equiv.Perm
variable {n : ℕ}

public theorem eq_one_of_fix {g : Perm (Fin n)} {u v : Fin n} (hs : sign g = 1)
    (hfix : ∀ w, w ≠ u → w ≠ v → g w = w) : g = 1 := by
  have hsub : g.supportFinset ⊆ {u, v} := fun w hw => by
    by_contra hcon
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
    exact Perm.mem_supportFinset_iff.1 hw (hfix w hcon.1 hcon.2)
  have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
  rcases (by omega : g.supportFinset.card = 0 ∨ g.supportFinset.card = 1 ∨ g.supportFinset.card = 2) with h | h | h
  · exact Perm.card_supportFinset_eq_zero.1 h
  · exact absurd h (Perm.card_supportFinset_ne_one g)
  · have := (Perm.card_supportFinset_eq_two.1 h).sign_eq
    rw [hs] at this
    exact absurd this (by decide)

end CFSG.GroupTheory.AltCore

namespace CFSG.ComponentClassification.RankTwoAlt
open Equiv
open Equiv.Perm
open scoped commutatorElement
variable {β : Type*}

public theorem perm_apply_inv (σ : Perm β) (b : β) : σ (σ⁻¹ b) = b :=
  σ.apply_symm_apply b

end CFSG.ComponentClassification.RankTwoAlt

namespace CFSG.Quasithin.H13.U3.GC137.SQ

public theorem card_dvd_factorial_index {Y : Type} [Group Y] [Finite Y] [IsSimpleGroup Y]
    {H : Subgroup Y} (hH : H ≠ ⊤) : Nat.card Y ∣ (H.index).factorial := by
  have hcore : H.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  have := H.index_normalCore_dvd_factorial_index
  rwa [hcore, Subgroup.index_bot] at this

end CFSG.Quasithin.H13.U3.GC137.SQ

namespace CFSG.GH74.E2
open Subgroup
open Pointwise
open Subgroup

public theorem exists_conj_into_sylow {C : Type} [Group C] [Finite C] (S : Sylow 2 C) {x : C}
    (hx2 : x * x = 1) : ∃ g : C, g * x * g⁻¹ ∈ (S : Subgroup C) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf x ∣ 2 ^ 1 := by
    simpa [sq] using orderOf_dvd_of_pow_eq_one (show x ^ 2 = 1 by rw [sq]; exact hx2)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord
  have hZ : IsPGroup 2 ↥(Subgroup.zpowers x) :=
    IsPGroup.of_card (n := i) (by rw [Nat.card_zpowers, hi])
  obtain ⟨S', hS'⟩ := hZ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C S' S
  refine ⟨g, ?_⟩
  have hx' : x ∈ (S' : Subgroup C) := hS' (Subgroup.mem_zpowers x)
  have h1 : (MulAut.conj g) • x ∈ (MulAut.conj g) • (S' : Subgroup C) :=
    Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) _ hx'
  have h2 : ((g • S' : Sylow 2 C) : Subgroup C) = (MulAut.conj g) • (S' : Subgroup C) := rfl
  rw [hg] at h2
  rw [h2]
  simpa using h1

end CFSG.GH74.E2

namespace CFSG.LieType.BorelTits

public theorem exists_conj_mem_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) {Q : Subgroup G} (hQ : IsPGroup p Q) :
    ∃ g : G, ∀ q ∈ Q, g⁻¹ * q * g ∈ (S : Subgroup G) := by
  obtain ⟨T, hQT⟩ := hQ.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S T
  refine ⟨g, fun q hq => ?_⟩
  have h := hQT hq
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h
  simpa [MulAut.smul_def, mul_assoc] using h

end CFSG.LieType.BorelTits

namespace CFSG.LocalAnalysis.GLTheoremA.CatB

public theorem card_eq_range_mul_ker {H N : Type*} [Group H] [Finite H] [Group N] (ψ : H →* N) :
    Nat.card H = Nat.card ψ.range * Nat.card ψ.ker := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker

end CFSG.LocalAnalysis.GLTheoremA.CatB

namespace CFSG.AGLEmbedding.CoreD2
variable {X : Type*} [Group X]

public theorem mem_normalizer_closure_pair [Finite X] {u v g : X} {α β γ δ : ℕ}
    (h1 : g * u = (u ^ α * v ^ β) * g) (h2 : g * v = (u ^ γ * v ^ δ) * g) :
    g ∈ Subgroup.normalizer ((Subgroup.closure ({u, v} : Set X) : Subgroup X) : Set X) := by
  have hu : u ∈ Subgroup.closure ({u, v} : Set X) := Subgroup.subset_closure (by simp)
  have hv : v ∈ Subgroup.closure ({u, v} : Set X) := Subgroup.subset_closure (by simp)
  have hcu : g * u * g⁻¹ ∈ Subgroup.closure ({u, v} : Set X) := by
    rw [mul_inv_eq_iff_eq_mul.2 h1]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hu _) (Subgroup.pow_mem _ hv _)
  have hcv : g * v * g⁻¹ ∈ Subgroup.closure ({u, v} : Set X) := by
    rw [mul_inv_eq_iff_eq_mul.2 h2]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hu _) (Subgroup.pow_mem _ hv _)
  have hle : Subgroup.closure ({u, v} : Set X) ≤
      (Subgroup.closure ({u, v} : Set X)).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hcu, hcv⟩
  exact Subgroup.mem_normalizer_fintype fun n hn => hle hn

end CFSG.AGLEmbedding.CoreD2

namespace CFSG.ComponentClassification.AschbacherToolkit.CyclicCentralizer
variable {G : Type*} [Group G]

public theorem exists_orderOf_eq_two_pow (hG : IsPGroup 2 G) (g : G) : ∃ m : ℕ, orderOf g = 2 ^ m := by
  obtain ⟨k, hk⟩ := hG g
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨m, hm⟩

end CFSG.ComponentClassification.AschbacherToolkit.CyclicCentralizer

namespace CFSG

open scoped Pointwise in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.relIndex_sup_eq_relIndex_of_le_normalizer {G : Type} [Group G] {A B : Subgroup G}
    (hB : B ≤ Subgroup.normalizer (A : Set G)) : B.relIndex (A ⊔ B) = B.relIndex A := by
  unfold Subgroup.relIndex Subgroup.index
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (Subgroup.quotientSubgroupOfEmbeddingOfLE B
    (le_sup_left : A ≤ A ⊔ B)) ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE B
    (le_sup_left : A ≤ A ⊔ B)).injective, ?_⟩
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
  have hy' : y ∈ (A : Set G) * (B : Set G) :=
    (Subgroup.coe_mul_of_right_le_normalizer_left A B hB) ▸ hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hy'
  refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  simpa using hb

end CFSG

namespace CFSG.Semidihedral.Principal.SignSymmetric
open scoped Classical
universe u
variable {H : Type u} [Group H] {W : Subgroup H} [W.Normal]

omit [W.Normal] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec13.mul_comm_of_isCyclic [IsCyclic W] {a b : H} (ha : a ∈ W) (hb : b ∈ W) : a * b = b * a :=
  Subgroup.mem_centralizer_iff.mp (le_centralizer_self_of_cyclic W hb) a ha

end CFSG.Semidihedral.Principal.SignSymmetric
