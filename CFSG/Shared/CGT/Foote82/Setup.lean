module

public import CFSG.CGT.Foote82.Setup
import CFSG.RankThree.PartTwo.Sec19.SimsItem316SmallModels

namespace CFSG.CGT.Foote82.BranchAAux
open CFSG.Quasithin.G11
open CFSG.QuasithinUnique
open CFSG.RankThree.PartTwo
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem altNatural_of_omegaPlus {L : Subgroup (GLV V)} (h : IsOmegaPlusModule L 3) :
    IsAltNaturalModule L 8 := by
  obtain ⟨φ, ψ, hψ⟩ := CFSG.RankThree.PartTwo.Sec19.SimsItem316Small.omegaPlusTwo_three_model
  obtain ⟨α, hα, β, hβ, hβk, hR⟩ := h
  refine ⟨φ.toMonoidHom.comp α, φ.surjective.comp hα, ψ.toAddMonoidHom.comp β,
    ψ.surjective.comp hβ, ?_, ?_⟩
  · rw [← hβk]
    ext w
    simp
  · intro ℓ w w' hw x hx
    have h1 := hR ℓ w w' hw
    show ψ (β w') = _
    rw [h1]
    exact hψ (α ℓ) (β w) x hx

end CFSG.CGT.Foote82.BranchAAux
