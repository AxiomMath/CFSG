module

public import CFSG.RankThree.LocalRank.ThetaPlaneAlpha
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem thetaAlpha_subgroupOf_map_ne_bot_iff {M M' : Type*} [Group M] [Group M'] [Finite M]
    (Ψ : M ≃* M') (X Y : Subgroup M) :
    thetaAlpha 3 ((X.map Ψ.toMonoidHom).subgroupOf (Y.map Ψ.toMonoidHom)) ≠ ⊥ ↔
      thetaAlpha 3 (X.subgroupOf Y) ≠ ⊥ := by
  have : Finite M' := Finite.of_equiv M Ψ.toEquiv
  let ρ := Y.equivMapOfInjective Ψ.toMonoidHom Ψ.injective
  have hρ : (X.subgroupOf Y).map ρ.toMonoidHom =
      (X.map Ψ.toMonoidHom).subgroupOf (Y.map Ψ.toMonoidHom) := by
    ext z
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, Subgroup.mem_subgroupOf.mp hy, rfl⟩
    · intro hz
      obtain ⟨y, rfl⟩ := ρ.surjective z
      refine ⟨y, Subgroup.mem_subgroupOf.mpr ?_, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hz
      have : x = y := Ψ.injective hxy
      exact this ▸ hx
  rw [← hρ, ← thetaAlpha_map_equiv Nat.prime_three, Ne, Ne,
    Subgroup.map_eq_bot_iff_of_injective _ ρ.injective]

end CFSG.RankThree.PartTwo.Sec13
