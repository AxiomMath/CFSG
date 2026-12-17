module

public import CFSG.RankThree.PartTwo.Sec18.Item189Steps
public import CFSG.Monster.B.TwoA.Census.PermClasses
public import CFSG.RankThree.PartTwo.Sec15.Sylow155E0Defs

public section

namespace CFSG.RankThree.PartTwo.Sec15

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec13
  CFSG.RankThree.PartTwo.Sec14 CFSG.RankThree.LocalRank CFSG.GH74.GLS CFSG.PGLModel

variable {G : Type} [Group G] [Finite G]

abbrev Res1C (A L : Subgroup G) : Subgroup G :=
  Subgroup.centralizer ((A ⊓ L : Subgroup G) : Set G)

abbrev Res1Q (A L : Subgroup G) : Type :=
  ↥(Res1C A L) ⧸ CFSG.pPrimeCore 3 ↥(Res1C A L)

@[expose] def Res1Comp (A : Subgroup G) (c : G) (L : Subgroup G) (Yc : Subgroup (Res1Q A L)) :
    Prop :=
  CFSG.IsComponent Yc ∧
  c ∈ (Yc.comap (QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)))).map (Res1C A L).subtype ∧
  ((A ⊓ L).subgroupOf (Res1C A L)).map (QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L))) ⊓
    Yc = ⊥

@[expose] def Res1BalFail (A L M : Subgroup G) : Prop :=
  ∃ g ∈ pPrimeCoreOf 3 (Subgroup.centralizer (A : Set G)) ⊓ M,
    g ∈ Subgroup.centralizer (delta A (lB A) (CFSG.Open.pCoreOf 2 M) : Set G) ∧
    Odd (orderOf g) ∧
    ¬ ⁅CFSG.Open.pCoreOf 2 M ⊓ Res1C A L, Subgroup.zpowers g⁆ ≤ pPrimeCoreOf 3 (Res1C A L)

@[expose] def Res1AtOf (A : Subgroup G) (c : G) (L M : Subgroup G) (Yc : Subgroup (Res1Q A L)) :
    Prop :=
  IsHyperplane A (A ⊓ L) ∧
  (∀ b ∈ A ⊓ L, b ≠ 1 → Subgroup.zpowers b ∉ omegaA A) ∧
  ¬ CFSG.ABGLocalTools.IsPConstrained 3 ↥(Res1C A L) ∧
  Res1Comp A c L Yc ∧ Res1BalFail A L M

@[expose] def Res1TypeFact : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G) (c : G) (L : Subgroup G)
    (Yc : Subgroup (Res1Q A L)), Sec14Std G A c L → IsHyperplane A (A ⊓ L) →
    (∀ b ∈ A ⊓ L, b ≠ 1 → Subgroup.zpowers b ∉ omegaA A) → Res1Comp A c L Yc →
      IsSimpleGroup ↥Yc ∧ Sec18.IsRankOneType189 ↥Yc

@[expose] def Res1OddL2Type (Y : Type) [Group Y] : Prop :=
  ∃ (p f : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ p ≠ 3 ∧ 1 ≤ f ∧
    Nonempty (Y ≃* projSL 2 (GaloisField p f))

@[expose] def Res1OddL3Type (Y : Type) [Group Y] : Prop :=
  (∃ (p f : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ 1 ≤ f ∧ p ^ f % 3 = 2 ∧
      Nonempty (Y ≃* projSL 3 (GaloisField p f))) ∨
  (∃ (p f : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ 1 ≤ f ∧ p ^ f % 3 = 1 ∧
      Nonempty (Y ≃* projSU 3 p f))

@[expose] def Res1J1Type (Y : Type) [Group Y] : Prop :=
  Nonempty (Y ≃* CFSG.Blueprint.NativeSporadic.J1)

@[expose] def Res1SmallType (Y : Type) [Group Y] : Prop :=
  Nonempty (Y ≃* projSL 2 (GaloisField 2 2)) ∨ Nonempty (Y ≃* projSL 3 (GaloisField 2 1))

@[expose] def Res1L2OddType (Y : Type) [Group Y] : Prop :=
  ∃ n : ℕ, Odd n ∧ Nonempty (Y ≃* projSL 2 (GaloisField 2 n))

@[expose] def Res1MidType (Y : Type) [Group Y] : Prop :=
  (∃ n : ℕ, 6 ≤ n ∧ n % 4 = 2 ∧ Nonempty (Y ≃* projSL 2 (GaloisField 2 n))) ∨
  (∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (Y ≃* projSL 3 (GaloisField 2 n)))

@[expose] def Res1OpenType (Y : Type) [Group Y] : Prop :=
  (∃ n : ℕ, 0 < n ∧ 4 ∣ n ∧ Nonempty (Y ≃* projSL 2 (GaloisField 2 n))) ∨
  (∃ n : ℕ, 0 < n ∧ Even n ∧ Nonempty (Y ≃* projSU 3 2 n))

@[expose] def Step155HostE0WRes1Type (P : ∀ (Y : Type) [Group Y], Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G) (c : G) (L : Subgroup G),
    Sec15R G A c L →
    Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (Subgroup.zpowers c : Set G) →
    Sec14Std G A c L → ∀ X K Y M T P' : Subgroup G, Ctx155 A X K Y M T → MaxT155 A X K T →
    Above155w A X → End155N A X K Y M T P' → Item146 A (lB A) →
    CFSG.Open.pCoreOf 2 Y ≤ P' →
    delta A (lB A) M ≤ Subgroup.normalizer (X : Set G) →
    ∀ Yc : Subgroup (Res1Q A L), Res1AtOf A c L M Yc → IsSimpleGroup ↥Yc → P ↥Yc →
      layerOddPreimage (delta A (lB A) (CFSG.Open.pCoreOf 2 Y ⊔ pPrimeCoreOf 3 (u155 A M X))) ≤
        n155 A K

end CFSG.RankThree.PartTwo.Sec15

end

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_res1C {A : Subgroup G} (hA : CFSG.Assembly.IsElemAbelian 3 A)
    (L : Subgroup G) : A ≤ Res1C A L := by
  intro a ha
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  exact congrArg Subtype.val (hA.1.is_comm.comm ⟨b, (Subgroup.mem_inf.mp hb).1⟩ ⟨a, ha⟩)

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem centralizer_le_res1C (A L : Subgroup G) :
    Subgroup.centralizer (A : Set G) ≤ Res1C A L := fun _x hx =>
  Subgroup.mem_centralizer_iff.mpr fun b hb =>
    Subgroup.mem_centralizer_iff.mp hx b (Subgroup.mem_inf.mp hb).1

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem res1_comm_point {A L : Subgroup G} {c : G} (hcA : c ∈ A)
    {c' x : ↥(Res1C A L)} (hc' : (c' : G) = c)
    (hx : (x : G) ∈ Subgroup.centralizer (A : Set G)) :
    QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) x *
        QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) c' =
      QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) c' *
        QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) x := by
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  show (x : G) * (c' : G) = (c' : G) * (x : G)
  rw [hc']
  exact (Subgroup.mem_centralizer_iff.mp hx c hcA).symm

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec13
open CFSG.RankThree.PartTwo.Sec14
variable {G : Type} [Group G] [Finite G]

public theorem res1_not_mem {A : Subgroup G} {c : G} {L : Subgroup G} {Yc : Subgroup (Res1Q A L)}
    (hS : Sec14Std G A c L) (hcomp : Res1Comp A c L Yc) : c ∉ L := by
  intro hcL
  obtain ⟨-, ⟨c', hc'Y, hc'⟩, hbot⟩ := hcomp
  obtain ⟨hcA, hcard, -⟩ := zpowers_mem_omegaA_iff.mp hS.zpowers_mem_omegaA
  have hc3 : orderOf c = 3 := by
    rw [← Nat.card_zpowers]
    exact hcard
  have hmem : QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) c' ∈
      ((A ⊓ L).subgroupOf (Res1C A L)).map
        (QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L))) := by
    refine ⟨c', ?_, rfl⟩
    show c' ∈ (A ⊓ L).subgroupOf (Res1C A L)
    rw [Subgroup.mem_subgroupOf]
    have : (c' : G) = c := hc'
    rw [this]
    exact ⟨hcA, hcL⟩
  have h1 : QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥(Res1C A L)) c' = 1 := by
    have h := Subgroup.mem_inf.mpr ⟨hmem, hc'Y⟩
    rw [hbot] at h
    exact h
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have hord : orderOf c' = 3 := by
    rw [← hc3, ← hc']
    exact (Subgroup.orderOf_coe c').symm
  have hdvd : 3 ∣ Nat.card (CFSG.pPrimeCore 3 ↥(Res1C A L)) := by
    have h := orderOf_dvd_natCard (⟨c', h1⟩ : CFSG.pPrimeCore 3 ↥(Res1C A L))
    rwa [Subgroup.orderOf_mk, hord] at h
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp CFSG.pPrimeCore_coprime_card) hdvd

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1
