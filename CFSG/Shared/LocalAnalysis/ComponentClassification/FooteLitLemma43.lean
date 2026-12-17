module

public import CFSG.GH74.Generic.BProg.Stage2Defs
import CFSG.Walter.AStar.Subnormal

namespace CFSG.GH74.Generic.BProg.B2.T3Sect13C1
open CFSG
open CFSG.GH74
open CFSG.GH74.Generic
open CFSG.GH74.Generic.BProg
open Subgroup
variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {M : Subgroup G}

public theorem exists_equiv_barIn {K M : Subgroup G} (hKM : K ≤ M) (hKc : IsComponent (barIn M K)) :
    Nonempty ((↥K ⧸ pPrimeCore 2 ↥K) ≃* ↥(barIn M K)) := by
  let φ : ↥K →* ↥(barIn M K) :=
    ((QuotientGroup.mk' (pPrimeCore 2 ↥M)).comp (Subgroup.inclusion hKM)).codRestrict (barIn M K)
      (fun k => ⟨Subgroup.inclusion hKM k, k.2, rfl⟩)
  have hφs : Function.Surjective φ := by
    rintro ⟨y, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  have hker : φ.ker ≤ pPrimeCore 2 ↥K :=
    (MonoidHom.ker_codRestrict _ _ _).le.trans (ComponentClassification.FooteLit.ker_le_pPrimeCore hKM)
  obtain ⟨Z, hZn, hodd, ⟨e⟩⟩ := Prop31.exists_odd_quotient_equiv φ hφs hker
  have hcore : pPrimeCore 2 (Mbar M) = ⊥ := CFSG.pPrimeCore_quotient_pPrimeCore_eq_bot 2
  have hsub : (Z.map (barIn M K).subtype).IsSubnormal := by
    refine Subgroup.IsSubnormal.trans (Subgroup.map_subtype_le Z) ?_ hKc.2
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (barIn M K).subtype_injective]
    exact hZn.isSubnormal
  have hodd' : Odd (Nat.card ↥(Z.map (barIn M K).subtype)) := by
    rw [Subgroup.card_map_of_injective (barIn M K).subtype_injective]
    exact hodd
  have hbot := CFSG.Walter.eq_bot_of_isSubnormal_of_odd hcore hsub hodd'
  have hZ : Z = ⊥ := (Subgroup.map_eq_bot_iff_of_injective Z (barIn M K).subtype_injective).1 hbot
  subst hZ
  exact ⟨e.trans (QuotientGroup.quotientBot (G := ↥(barIn M K)))⟩

end CFSG.GH74.Generic.BProg.B2.T3Sect13C1
