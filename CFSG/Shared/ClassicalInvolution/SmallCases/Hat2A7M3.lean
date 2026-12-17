module

public import CFSG.ClassicalInvolution.SmallCases.Hat2A7M3
import CFSG.ClassicalInvolution.SmallCases.Hat2A7M2

namespace CFSG.ClassicalInvolution.Hat2A7S.N
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Hat2A7M.Asc77.T7F2 (Hyp25T)
open scoped MatrixGroups commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {Ω : Set (Subgroup G)} {K : Subgroup G} {K' : Subgroup G} {W : Subgroup G} {S : Sylow 2 G} {R : Subgroup G} {R' : Subgroup G} {z : G} {t : G} {u₁ : G} {u₂ : G} {t' : G}

public theorem eq_conj_z_of_commute_order_four (h : Hyp25T Ω K K' W S R R' z t u₁ u₂ t')
    {c g y₀ : G} (hy₀ : y₀ ∈ conjSub c K') (hy4 : orderOf y₀ = 4)
    (hcomm : (g * z * g⁻¹) * y₀ = y₀ * (g * z * g⁻¹)) : g * z * g⁻¹ = c * z * c⁻¹ := by
  by_contra hne
  have hJ : conjSub c K' ∈ Ω := h.hΩ.conjInvariant c K' h.hK'
  have ha : IsUniqueInvolution (conjSub c K') (c * z * c⁻¹) := h.hz'.conj c
  exact Hat2A7M.Asc77.T7ER.not_commute_of_conj h.hs h.hyp.hW h.hyp.hE4 hJ ha hne hy₀ hy4 hcomm

end CFSG.ClassicalInvolution.Hat2A7S.N
