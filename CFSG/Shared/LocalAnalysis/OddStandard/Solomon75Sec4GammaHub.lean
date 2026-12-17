module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Thm11Defs
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec4GammaHub
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem sca_exists_ne_of_isAhatIntr {J : Subgroup X} {s : X} (hJ : IsAhatIntr X s J) :
    ∃ r ∈ J, r ^ 2 = 1 ∧ r ≠ 1 ∧ r ≠ s := by
  obtain ⟨hJC, hsJ, -, m, hm, hdc⟩ := hJ
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, y, -, hy2, hyZ, -⟩ := AhatData.exists_hub hm (AhatData.CoverSetup.ofCover hdc)
  have hodd : Odd (Nat.card (pPrimeCore 2 ↥J)) := Nat.coprime_two_left.mp pPrimeCore_coprime_card
  obtain ⟨r, hr2, hry⟩ :=
    exists_sq_eq_one_mk_eq (pPrimeCore 2 ↥J) hodd y (by rw [sq]; exact hy2)
  have hsZ : (⟨s, hsJ⟩ : ↥J) ∈ center ↥J := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (hJC g.2))
  have hmkZ : ∀ z : ↥J, z ∈ center ↥J →
      (z : ↥J ⧸ pPrimeCore 2 ↥J) ∈ center (↥J ⧸ pPrimeCore 2 ↥J) := fun z hz =>
    Subgroup.map_center_le_center (f := QuotientGroup.mk' (pPrimeCore 2 ↥J))
      (QuotientGroup.mk'_surjective _) (Subgroup.mem_map_of_mem _ hz)
  refine ⟨r, r.2, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val hr2
    simpa using h
  · intro h
    have hr : r = 1 := Subtype.ext h
    apply hyZ
    rw [← hry, hr, QuotientGroup.mk_one]
    exact Subgroup.one_mem _
  · intro h
    have hr : r = ⟨s, hsJ⟩ := Subtype.ext h
    apply hyZ
    rw [← hry, hr]
    exact hmkZ _ hsZ

end CFSG.OddStandard.Solomon75
