module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.OddCore

public noncomputable section

namespace CFSG.ABGTheoremB

open scoped Pointwise

universe u

variable {G : Type u} [Group G]

@[expose] def oddCoreIn (H : Subgroup G) : Subgroup G :=
  (CFSG.oddCore H).map H.subtype

@[expose] def solvRadIn (H : Subgroup G) : Subgroup G :=
  (CFSG.solvableRadical H).map H.subtype

@[expose] def pCoreIn (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (CFSG.pCore p H).map H.subtype

@[expose] def pPrimeCoreIn (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (CFSG.pPrimeCore p H).map H.subtype

@[expose] def pPrimePCoreIn (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (CFSG.Op_p'p p H).map H.subtype

@[expose] def IsPLocal (p : ℕ) (H : Subgroup G) : Prop :=
  ∃ R : Subgroup G, R ≠ ⊥ ∧ IsPGroup p R ∧ H = Subgroup.normalizer (R : Set G)

@[expose] def signalizers (H X : Subgroup G) (p : ℕ) : Set (Subgroup G) :=
  {R | R ≤ H ∧ IsPGroup p R ∧ X ≤ Subgroup.normalizer (R : Set G) ∧ R ⊓ X = ⊥}

@[expose] def signalizersPerm (H X Y : Subgroup G) (p : ℕ) : Set (Subgroup G) :=
  {R | R ∈ signalizers H X p ∧ (R : Set G) * (Y : Set G) = (Y : Set G) * (R : Set G)}

@[expose] def maximals (𝓢 : Set (Subgroup G)) : Set (Subgroup G) :=
  {R | R ∈ 𝓢 ∧ ∀ R' ∈ 𝓢, R ≤ R' → R' = R}

theorem oddCoreIn_le (H : Subgroup G) : oddCoreIn H ≤ H :=
  Subgroup.map_subtype_le _

theorem solvRadIn_le (H : Subgroup G) : solvRadIn H ≤ H :=
  Subgroup.map_subtype_le _

theorem pCoreIn_le (p : ℕ) (H : Subgroup G) : pCoreIn p H ≤ H :=
  Subgroup.map_subtype_le _

theorem pPrimeCoreIn_le (p : ℕ) (H : Subgroup G) : pPrimeCoreIn p H ≤ H :=
  Subgroup.map_subtype_le _

theorem pPrimePCoreIn_le (p : ℕ) (H : Subgroup G) : pPrimePCoreIn p H ≤ H :=
  Subgroup.map_subtype_le _

theorem le_normalizer_oddCoreIn (H : Subgroup G) :
    H ≤ Subgroup.normalizer ((oddCoreIn H : Subgroup G) : Set G) :=
  le_normalizer_map_subtype' H (CFSG.oddCore H)

theorem odd_card_oddCoreIn [Finite G] (H : Subgroup G) : Odd (Nat.card (oddCoreIn H)) := by
  rw [oddCoreIn, Nat.card_congr ((CFSG.oddCore H).equivMapOfInjective H.subtype
    H.subtype_injective).toEquiv.symm]
  exact ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore H

theorem le_oddCoreIn {H K : Subgroup G} (hKH : K ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (K : Set G)) (hodd : Odd (Nat.card K)) :
    K ≤ oddCoreIn H := by
  have hnormal : (K.subgroupOf H).Normal := by
    constructor
    intro a ha h
    have hmem := (Subgroup.mem_normalizer_iff.mp (hnorm h.property)) a
    exact hmem.mp ha
  have hodd' : Odd (Nat.card (K.subgroupOf H)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv]
  have hle : K.subgroupOf H ≤ CFSG.oddCore H := le_sSup ⟨hnormal, hodd'⟩
  intro k hk
  exact ⟨⟨k, hKH hk⟩, hle hk, rfl⟩

end CFSG.ABGTheoremB

end

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_oddCoreIn_of_subgroupOf {H Y : Subgroup G} (hYH : Y ≤ H)
    (h : Y.subgroupOf H ≤ CFSG.oddCore H) : Y ≤ oddCoreIn H :=
  fun y hy => ⟨⟨y, hYH hy⟩, h hy, rfl⟩

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.ABGTheoremB.le_solvRadIn_of_isSolvable {H K : Subgroup G} (hKH : K ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (K : Set G)) (hK : Group.IsSolvable K) :
    K ≤ solvRadIn H := by
  have hnormal : (K.subgroupOf H).Normal := by
    constructor
    intro a ha h
    exact (Subgroup.mem_normalizer_iff.mp (hnorm h.property) a).mp ha
  have hsolv : Group.IsSolvable (K.subgroupOf H) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hKH).injective
  have hle : K.subgroupOf H ≤ CFSG.solvableRadical H := le_sSup ⟨hnormal, hsolv⟩
  intro k hk
  exact ⟨⟨k, hKH hk⟩, hle hk, rfl⟩

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB.V56
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem le_pPrimeCoreIn {p : ℕ} {X H : Subgroup G} (hXH : X ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (X : Set G)) (hX : Nat.Coprime p (Nat.card X)) :
    X ≤ pPrimeCoreIn p H := by
  have hnormal : (X.subgroupOf H).Normal := by
    constructor
    intro a ha h
    exact (Subgroup.mem_normalizer_iff.mp (hnorm h.property) a).mp ha
  have hcard : Nat.card (X.subgroupOf H) = Nat.card X :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXH).toEquiv
  have hle : X.subgroupOf H ≤ CFSG.pPrimeCore p H :=
    le_sSup ⟨hnormal, by rw [hcard]; exact hX⟩
  intro x hx
  exact ⟨⟨x, hXH hx⟩, hle hx, rfl⟩

end CFSG.ABGTheoremB.V56

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem normalizer_le_normalizer_oddCoreIn_v3 (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (oddCoreIn H : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg ⊢
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have hle : (oddCoreIn H).map (MulAut.conj g).toMonoidHom ≤ oddCoreIn H := by
    apply le_oddCoreIn
    · exact (Subgroup.map_mono (oddCoreIn_le H)).trans hg.le
    · rw [← Subgroup.map_equiv_normalizer_eq]
      exact hg.ge.trans (Subgroup.map_mono (le_normalizer_oddCoreIn H))
    · rw [Subgroup.card_map_of_injective hinj]
      exact odd_card_oddCoreIn H
  exact Subgroup.eq_of_le_of_card_ge hle (Subgroup.card_map_of_injective hinj).ge

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem le_oddCoreIn_of_hasNormalPComplement {X K : Subgroup G}
    (hX : CFSG.HasNormalPComplement 2 X) (hKX : K ≤ X) (hK : Odd (Nat.card K)) :
    K ≤ oddCoreIn X := by
  obtain ⟨N, hN, hcop, h2⟩ := hX
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNO : N ≤ CFSG.oddCore X := le_sSup ⟨hN, Nat.coprime_two_left.mp hcop⟩
  set K' : Subgroup X := K.subgroupOf X
  have hK' : Odd (Nat.card K') := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKX).toEquiv]
  have himg2 : IsPGroup 2 (K'.map (QuotientGroup.mk' N)) := h2.to_subgroup _
  have himgodd : Odd (Nat.card (K'.map (QuotientGroup.mk' N))) :=
    hK'.of_dvd_nat (Subgroup.card_map_dvd _ _)
  have hbot : K'.map (QuotientGroup.mk' N) = ⊥ := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp himg2
    rw [hn] at himgodd
    rcases n with _ | n
    · rw [pow_zero] at hn
      exact Subgroup.card_eq_one.mp hn
    · exact absurd himgodd (by rw [Nat.not_odd_iff_even]; exact (even_two.pow_of_ne_zero
        (Nat.succ_ne_zero n)))
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
  intro k hk
  exact ⟨⟨k, hKX hk⟩, hNO (hbot hk), rfl⟩

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem exists_le_mem_maximals [Finite G] {𝓢 : Set (Subgroup G)} {X : Subgroup G}
    (hX : X ∈ 𝓢) : ∃ Y ∈ maximals 𝓢, X ≤ Y := by
  obtain ⟨Y, hXY, hY⟩ := (Set.toFinite 𝓢).exists_le_maximal hX
  exact ⟨Y, ⟨hY.1, fun R hR hYR => le_antisymm (hY.2 hR hYR) hYR⟩, hXY⟩

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.Wreathed.OriginalAllPrime.IVFacts
open CFSG.ABGTheoremB
variable {G : Type} [Group G]

public theorem mem_oddCoreIn_of_odd [Finite G] {C P : Subgroup G} (hP : IsPGroup 2 P)
    (hC : oddCoreIn C ⊔ P = C) {c : G} (hc : c ∈ C) (hodd : Odd (orderOf c)) :
    c ∈ oddCoreIn C := by
  have hPC : P ≤ C := hC ▸ le_sup_right
  set K : Subgroup C := CFSG.oddCore C with hK
  have hKn : K.Normal := CFSG.oddCore_normal C
  set Q : Subgroup C := P.subgroupOf C with hQ
  have hsup : K ⊔ Q = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [Subgroup.map_sup, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hQ,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hPC]
    exact hC
  have hmem : (⟨c, hc⟩ : C) ∈ K ⊔ Q := by rw [hsup]; trivial
  obtain ⟨k, hk, x, hx, hkx⟩ := Subgroup.mem_sup_of_normal_left.mp hmem
  set π := QuotientGroup.mk' K with hπ
  have hk1 : π k = 1 := by
    rw [← MonoidHom.mem_ker, hπ, QuotientGroup.ker_mk']
    exact hk
  have hπx : π ⟨c, hc⟩ = π x := by
    rw [← hkx, map_mul, hk1, one_mul]
  obtain ⟨j, hj⟩ := (hP.to_le le_rfl) ⟨(x : G), Subgroup.mem_subgroupOf.mp hx⟩
  have hxj : x ^ 2 ^ j = 1 := Subtype.ext (by simpa using congrArg Subtype.val hj)
  have h1 : (π ⟨c, hc⟩) ^ 2 ^ j = 1 := by rw [hπx, ← map_pow, hxj, map_one]
  have h2 : (π ⟨c, hc⟩) ^ orderOf c = 1 := by
    rw [← map_pow, show (⟨c, hc⟩ : C) ^ orderOf c = 1 from Subtype.ext (by simp), map_one]
  have hcop : Nat.Coprime (2 ^ j) (orderOf c) := (Nat.coprime_two_left.mpr hodd).pow_left j
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rw [hcop.gcd_eq_one, pow_one, ← MonoidHom.mem_ker, hπ, QuotientGroup.ker_mk'] at h3
  exact ⟨⟨c, hc⟩, h3, rfl⟩

end CFSG.Wreathed.OriginalAllPrime.IVFacts

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem isPGroup_pCoreIn (p : ℕ) (H : Subgroup G) : IsPGroup p (pCoreIn p H) :=
  CFSG.pCore_isPGroup.map H.subtype

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.ABGTheoremB.TotallyInverted.Sec10.le_pCoreIn {p : ℕ} {H K : Subgroup G} (hKH : K ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (K : Set G)) (hK : IsPGroup p K) : K ≤ pCoreIn p H := by
  have hnormal : (K.subgroupOf H).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).mpr hnorm
  have hp : IsPGroup p (K.subgroupOf H) := hK.comap_subtype
  have hle : K.subgroupOf H ≤ CFSG.pCore p H := le_sSup ⟨hnormal, hp⟩
  intro k hk
  exact ⟨⟨k, hKH hk⟩, hle hk, rfl⟩

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem le_normalizer_pCoreIn (p : ℕ) (H : Subgroup G) :
    H ≤ Subgroup.normalizer (pCoreIn p H : Set G) :=
  le_normalizer_map_subtype' H (CFSG.pCore p H)

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem le_pCoreIn {p : ℕ} {X H : Subgroup G} (hXH : X ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (X : Set G)) (hX : IsPGroup p X) : X ≤ pCoreIn p H := by
  have hnormal : (X.subgroupOf H).Normal := by
    constructor
    intro a ha h
    exact (Subgroup.mem_normalizer_iff.mp (hnorm h.property) a).mp ha
  have hle : X.subgroupOf H ≤ CFSG.pCore p H := le_sSup ⟨hnormal, hX.comap_subtype⟩
  intro k hk
  exact ⟨⟨k, hXH hk⟩, hle hk, rfl⟩

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy
