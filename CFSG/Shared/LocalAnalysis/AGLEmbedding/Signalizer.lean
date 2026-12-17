module

public import CFSG.Open.FusionDefs
public import CFSG.Open.RankThreeDefs
import CFSG.Goldschmidt.Steps.G310Basic
import CFSG.LocalAnalysis.AGLEmbedding.Signalizer

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem max65_exists_conj_sylow {M : Subgroup G} {f : ℕ} (hf : f.Prime) {S S' : Subgroup G}
    (hS : fusionIsSylowIn f S (rankThreePrimeCore 3 M))
    (hS' : fusionIsSylowIn f S' (rankThreePrimeCore 3 M)) :
    ∃ c ∈ rankThreePrimeCore 3 M, S' = S.map (MulAut.conj c).toMonoidHom := by
  have h3 : IsPGroup 3 ↥(⊥ : Subgroup G) := IsPGroup.of_bot
  obtain ⟨c, hc, hEq⟩ := CFSG.Goldschmidt.G310.exists_conj_of_invariant_sylows Nat.prime_three
    hf h3 (max65_core_not_dvd M) (by simp) hS hS' (by simp) (by simp)
  exact ⟨c, (mem_inf.mp hc).1, hEq⟩

end CFSG.LocalAnalysis.RankThreeTheoremC
