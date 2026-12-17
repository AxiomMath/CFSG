module

public import CFSG.GH74.GLS.C3.Layer1.St1PumpCalc
import CFSG.GH74.Generic.BProg.B1.Lift0

namespace CFSG.GH74.Generic.BProg.B3.S3Prop29Bal
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.C3.Layer1
open CFSG.GH74.GLS.TwoThin
open CFSG.GH74.Generic
open CFSG.GH74.Generic.BProg
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {x : G} {K : Subgroup G}

public theorem exists_canonical_equiv (hK : IsPCompIn 2 (centralizer ({x} : Set G)) K) :
    ∃ e : (↥K ⧸ pPrimeCore 2 ↥K) ≃* ↥(PumpCalc.bar x K),
      ∀ (k : G) (hk : k ∈ K), ((e (QuotientGroup.mk ⟨k, hk⟩) : ↥(PumpCalc.bar x K)) :
        barQ ↥(centralizer ({x} : Set G))) = barMk ↥(centralizer ({x} : Set G)) ⟨k, hK.1 hk⟩ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hKC : K ≤ centralizer ({x} : Set G) := hK.1
  set C : Subgroup G := centralizer ({x} : Set G) with hC
  let f : ↥K →* ↥(PumpCalc.bar x K) :=
    ((barMk ↥C).comp (Subgroup.inclusion hKC)).codRestrict (PumpCalc.bar x K)
      (fun k => ⟨⟨(k : G), hKC k.2⟩, Subgroup.mem_subgroupOf.2 k.2, rfl⟩)
  have hfs : Function.Surjective f := by
    rintro ⟨_, ⟨c, hc, rfl⟩⟩
    exact ⟨⟨(c : G), Subgroup.mem_subgroupOf.1 hc⟩, Subtype.ext rfl⟩
  have hker : f.ker = pPrimeCore 2 ↥K := by
    have h0 : f.ker = ((barMk ↥C).comp (Subgroup.inclusion hKC)).ker :=
      MonoidHom.ker_codRestrict _ _ _
    rw [h0]
    have hsub : (K.subgroupOf C).IsSubnormal := B1.isSubnormal_of_isPCompIn hK
    have hker2 := ker_restrict_eq_pPrimeCore hsub
    let ε : ↥K ≃* ↥(K.subgroupOf C) := (Subgroup.subgroupOfEquivOfLe hKC).symm
    ext k
    constructor
    · intro hk
      have hk' : ε k ∈ ((QuotientGroup.mk' (pPrimeCore 2 ↥C)).comp (K.subgroupOf C).subtype).ker := by
        rw [MonoidHom.mem_ker] at hk ⊢
        exact hk
      rw [hker2, ← pPrimeCore_map_iso 2 ε] at hk'
      obtain ⟨k', hk', hk'e⟩ := hk'
      have : k' = k := ε.injective hk'e
      rwa [this] at hk'
    · intro hk
      have hmem : ε k ∈ pPrimeCore 2 ↥(K.subgroupOf C) := by
        rw [← pPrimeCore_map_iso 2 ε]
        exact ⟨k, hk, rfl⟩
      rw [← hker2] at hmem
      rw [MonoidHom.mem_ker] at hmem ⊢
      exact hmem
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hfs), fun k hk => rfl⟩

end CFSG.GH74.Generic.BProg.B3.S3Prop29Bal
