module

public import CFSG.Foundations.Basic
public import CFSG.Open.FusionDefs

public section

namespace CFSG.Holt.General

open MulAction

variable (G : Type*) [Group G] (Ω : Type*) [MulAction G Ω]

structure IsHoltTriple (z : G) (α : Ω) : Prop where
  isPretransitive : IsPretransitive G Ω
  orderOf_eq_two : orderOf z = 2
  smul_eq_iff : ∀ ω : Ω, z • ω = ω ↔ ω = α
  exists_sylow : ∃ S : Sylow 2 G, z ∈ (S : Subgroup G) ∧
    (S : Subgroup G) ≤ Subgroup.centralizer {z}

variable {G}

@[expose] def oddCoreOf (B : Subgroup G) : Subgroup G :=
  (CFSG.pPrimeCore 2 B).map B.subtype

@[expose] def zStarIn (B : Subgroup G) : Subgroup B :=
  haveI : (CFSG.pPrimeCore 2 B).Normal := CFSG.pPrimeCore_normal
  (Subgroup.center (B ⧸ CFSG.pPrimeCore 2 B)).comap (QuotientGroup.mk' (CFSG.pPrimeCore 2 B))

instance zStarIn_normal (B : Subgroup G) : (zStarIn B).Normal := by
  have : (CFSG.pPrimeCore 2 B).Normal := CFSG.pPrimeCore_normal
  unfold zStarIn
  exact Subgroup.Normal.comap inferInstance _

@[expose] def stabilizerImage (α : Ω) (B : Subgroup G) : Subgroup (B ⧸ zStarIn B) :=
  ((stabilizer G α).subgroupOf B).map (QuotientGroup.mk' (zStarIn B))

variable (G)

@[expose] def IsGoodZ (α : Ω) (B : Subgroup G) : Prop :=
  (CFSG.Open.fusionIsBenderGroup (B ⧸ zStarIn B) ∧
      CFSG.IsStronglyEmbedded (stabilizerImage Ω α B)) ∨
    ∃ m : ℕ, 2 ≤ m ∧ ∃ e : (B ⧸ zStarIn B) ≃* alternatingGroup (Fin (2 * m + 1)),
      (stabilizerImage Ω α B).map e.toMonoidHom =
        stabilizer (alternatingGroup (Fin (2 * m + 1))) (0 : Fin (2 * m + 1))

end CFSG.Holt.General

end

namespace CFSG.Holt.H78.FinalC
open CFSG.Holt
open CFSG.Holt.General
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem odd_orderOf_of_mem_oddCoreOf {B : Subgroup G} {g : G} (hg : g ∈ oddCoreOf B) :
    Odd (orderOf g) := by
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := Nat.coprime_two_left.mp (CFSG.pPrimeCore_coprime_card (p := 2) (G := B))
  rw [Subgroup.coe_subtype, Subgroup.orderOf_coe]
  exact hc.of_dvd_nat (Subgroup.orderOf_dvd_natCard _ hb)

end CFSG.Holt.H78.FinalC

namespace CFSG.Holt.H78
open CFSG.Holt
open CFSG.Holt.General
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem le_oddCoreOf {B N : Subgroup G} (hNB : N ≤ B)
    (hnorm : ∀ b ∈ B, ∀ n ∈ N, b * n * b⁻¹ ∈ N) (hodd : ∀ n ∈ N, Odd (orderOf n)) :
    N ≤ oddCoreOf B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : (N.subgroupOf B).Normal := ⟨fun n hn b => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hnorm b b.2 n hn⟩
  have hcop : Nat.Coprime 2 (Nat.card (N.subgroupOf B)) := by
    rw [Nat.coprime_two_left]
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := N.subgroupOf B) 2
      (even_iff_two_dvd.mp h)
    have h1 := hodd ((n : B) : G) (Subgroup.mem_subgroupOf.mp n.2)
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hn] at h1
    exact Nat.not_odd_iff_even.mpr even_two h1
  intro n hn
  have hle : N.subgroupOf B ≤ CFSG.pPrimeCore 2 B :=
    le_sSup (show N.subgroupOf B ∈ {K : Subgroup B | K.Normal ∧ Nat.Coprime 2 (Nat.card K)} from
      ⟨hK, hcop⟩)
  exact ⟨⟨n, hNB hn⟩, hle (Subgroup.mem_subgroupOf.mpr hn), rfl⟩

end CFSG.Holt.H78

namespace CFSG.CGT.A8S
open CFSG.Holt.General
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Holt.H78.FinalC.conj_mem_oddCoreOf_of_mem {B : Subgroup G} {b q : G} (hb : b ∈ B)
    (hq : q ∈ oddCoreOf B) : b * q * b⁻¹ ∈ oddCoreOf B := by
  obtain ⟨q₀, hq₀, rfl⟩ := Subgroup.mem_map.mp hq
  exact ⟨_, (CFSG.pPrimeCore_normal (p := 2) (G := B)).conj_mem q₀ hq₀ ⟨b, hb⟩, rfl⟩

end CFSG.CGT.A8S

namespace CFSG.CGT.A8S
open CFSG.Holt.General
open scoped Pointwise
variable {G : Type} [Group G]

public theorem oddCoreOf_le (B : Subgroup G) : oddCoreOf B ≤ B :=
  Subgroup.map_subtype_le _

end CFSG.CGT.A8S

namespace CFSG.Holt.H78.FinalC
open CFSG.Holt
open CFSG.Holt.General
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_mem_oddCoreOf {B : Subgroup G} {g : G} (hg : g ∈ oddCoreOf B) {k : ℕ}
    (hk : g ^ 2 ^ k = 1) : g = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one hk
  have h2 := (Nat.coprime_two_right.mpr (odd_orderOf_of_mem_oddCoreOf hg)).pow_right k
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd h2 h1)

end CFSG.Holt.H78.FinalC
