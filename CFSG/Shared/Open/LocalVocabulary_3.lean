module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.LocalAnalysis.GLTheoremA.Timm
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem isTwoLocal_centralizer {z : G} (hz : orderOf z = 2) :
    IsTwoLocal (centralizer ({z} : Set G)) := by
  refine ⟨zpowers z, ?_, ?_, (normalizer_zpowers_eq hz).symm⟩
  · intro h
    have hmem : z ∈ zpowers z := mem_zpowers z
    rw [h, Subgroup.mem_bot] at hmem
    simp [hmem] at hz
  · apply IsPGroup.of_card_dvd_pow (n := 1)
    rw [Nat.card_zpowers, hz]
    norm_num

end CFSG.LocalAnalysis.GLTheoremA.Timm

namespace CFSG.LinearAlgebra.RootGroupSL

public lemma pCoreOf_conj_mem {G : Type*} [Group G] (p : ℕ) {H : Subgroup G} {n o : G}
    (hn : n ∈ H) (ho : o ∈ CFSG.Open.pCoreOf p H) :
    n * o * n⁻¹ ∈ CFSG.Open.pCoreOf p H := by
  obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp ho
  rw [← heq]
  refine Subgroup.mem_map.mpr ⟨⟨n, hn⟩ * h * ⟨n, hn⟩⁻¹, ?_, ?_⟩
  · exact (CFSG.pCore_normal (p := p) (G := ↥H)).conj_mem h hh ⟨n, hn⟩
  · rfl

end CFSG.LinearAlgebra.RootGroupSL

namespace CFSG.Quasithin.I4
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isTwoLocal_centralizer {z : G} (hz : orderOf z = 2) :
    IsTwoLocal (Subgroup.centralizer ({z} : Set G)) := by
  refine ⟨Subgroup.zpowers z, ?_, ?_, (normalizer_zpowers_eq_centralizer hz).symm⟩
  · intro h
    have : z ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_zpowers z
    rw [Subgroup.mem_bot] at this
    rw [this] at hz
    simp at hz
  · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])

end CFSG.Quasithin.I4
