module

public import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockAFiveDefs
public import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockDefs
public import CFSG.Quasithin.Background.E1Defs

namespace CFSG.AGLEmbedding

public theorem sixty_mem_of_isFiveComponent (hLB : LeviBlocksOfFiveComponents) {Y : Type}
    [Group Y] [Finite Y] {L P : Subgroup Y} (hPL : P ≤ L) {K : Type} [Group K] [Finite K]
    (ρ : K →* ↥L) (hρ : Function.Surjective ρ) (hker : ρ.ker ≤ Subgroup.center K) {𝒯 : Set ℕ}
    (hQ : HasLeviBlocks ↥((P.subgroupOf L).comap ρ) 𝒯) {C : Subgroup (↥P ⧸ CFSG.pCore 2 ↥P)}
    (hC : IsFiveComponent P C) : 60 ∈ 𝒯 := by
  obtain ⟨k, G, _, _, S, β, hkerβ, hpi, hcomm, hS, h𝒯⟩ := hQ
  obtain ⟨j, hq, h60⟩ := (hLB Y L P hPL K ρ hρ hker (Fin k) G S β hkerβ hpi hcomm hS).1 C hC
  exact h60 ▸ h𝒯 j hq

end CFSG.AGLEmbedding
