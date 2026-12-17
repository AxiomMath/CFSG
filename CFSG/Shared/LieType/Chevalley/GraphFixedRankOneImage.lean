module

public import CFSG.LieType.Chevalley.GraphFixedRankOneImage
import CFSG.LieType.Chevalley.LangRootRankOne
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.RankThree.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem orbitRankOneHom_E6_singleton_injective (hK : ringChar K ≠ 2) (σ : K →+* K)
    (a : Fin TwistTag.E6.foldedTag.rank) (ha : (TwistTag.E6.orbit a).card = 1) :
    Function.Injective (orbitRankOneHom TwistTag.E6 K σ a) := by
  obtain ⟨R, hRu, -, hRH, hRW, -, -, -, -, hRformula⟩ :=
    exceptional_fixed_rank_one_central_image TwistTag.E6 K σ a
  have hR : R = orbitRankOneHom TwistTag.E6 K σ a :=
    SL2_hom_ext (fun s => by rw [hRu, orbitRankOneHom_uSL])
      (fun u => by rw [hRH, orbitRankOneHom_HSL]) (by rw [hRW, orbitRankOneHom_WSL])
  have hform : ∀ g, R g = simpleRootSL2 TwistTag.E6.tag K (TwistTag.E6.orbitMin a)
      (Matrix.SpecialLinearGroup.map (orbitField TwistTag.E6 K σ a).subtype g) := by
    intro g
    rw [hRformula (simpleRootSL2 TwistTag.E6.tag K) (fun i c => simpleRootSL2_uSL i c)
      (fun i u => simpleRootSL2_HSL i u) (fun i => simpleRootSL2_WSL i) g, ha]
    simp only [List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, pow_zero, Equiv.Perm.coe_one, id_eq]
    rfl
  rw [← hR]
  intro A B hAB
  rw [hform, hform] at hAB
  exact SL2_map_injective _ (simpleRootSL2_injective hK _ hAB)

end CFSG.RankThree.Chevalley
