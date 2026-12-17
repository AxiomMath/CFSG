module

public import CFSG.LocalAnalysis.StandardType.GGLieBridgeHom
public import CFSG.LocalAnalysis.StandardType.GGSixLayerFactsExcSixEReduce

namespace CFSG.StandardType.LieCore

public theorem l10b5_partner_of_induces {L C G Y : Type} [Group L] [Group C] [Group G] [Group Y]
    {ψ : L →* G} {G₀ : Subgroup G} (hrange : ψ.range = G₀) (π : L →* C) (ρ : C →* Y)
    {θ : ↥G₀ →* Y} (hθ : ∀ (k : L) (h : ψ k ∈ G₀), θ ⟨ψ k, h⟩ = ρ (π k)) {d : G}
    {α : MulAut C} (hα : LayerSixE.GGInduces π ψ d α) {a : Y}
    (ha : ∀ c : C, ρ (α c) = a * ρ c * a⁻¹) : GGLiePartner G₀ θ d a := by
  intro x h
  have hx : (x : G) ∈ ψ.range := hrange.symm ▸ x.2
  obtain ⟨k, hk⟩ := hx
  have hmem : d * ψ k * d⁻¹ ∈ ψ.range := by
    rw [hrange, hk]
    exact h
  have hmemG : d * ψ k * d⁻¹ ∈ G₀ := hrange ▸ hmem
  obtain ⟨k', hk'⟩ := hmem
  have hd : d * (x : G) * d⁻¹ = ψ k' := by rw [← hk, ← hk']
  have hm' : ψ k' ∈ G₀ := hk' ▸ hmemG
  calc
    θ ⟨d * (x : G) * d⁻¹, h⟩ = θ ⟨ψ k', hm'⟩ := congrArg θ (Subtype.ext hd)
    _ = ρ (π k') := hθ k' hm'
    _ = ρ (α (π k)) := by rw [hα k k' hk']
    _ = a * ρ (π k) * a⁻¹ := ha (π k)
    _ = a * θ x * a⁻¹ := by
      have hx' : x = ⟨ψ k, hk ▸ x.2⟩ := Subtype.ext hk.symm
      rw [hx', hθ k (hk ▸ x.2)]

end CFSG.StandardType.LieCore
