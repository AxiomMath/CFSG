module

public import CFSG.LieType.Chevalley.ExactNormalFormE
import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs
import CFSG.LieType.Chevalley.OddF4G2AutomorphismNormalForm

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K]

public theorem even_G2_exists_exactNormalAut_zero_eq [Finite K] [CharP K 2] (hK : 4 ≤ Nat.card K)
    {β : MulAut (adjointGroup Tag.G2 K)} (hβ : β ∈ unipotentPairAut Tag.G2 K) :
    ∃ a σ, β = exactNormalAut Tag.G2 K a σ 0 := by
  have hβ' : β ∈ rootPairAut Tag.G2 K := mem_rootPairAut.2 fun i =>
    ⟨(even_G2_opposite_Sylow_stabilizer_fixes_simple_pairs K hK hβ i).1,
      (even_G2_opposite_Sylow_stabilizer_fixes_simple_pairs K hK hβ i).2⟩
  obtain ⟨p, hp, -⟩ := (ordinary_Chevalley_root_pair_common_field_parameter Tag.G2 K).1 β hβ'
  refine ⟨p.1, p.2, mulAut_ext_adjX_adjY (fun i c => ?_) fun i c => ?_⟩
  · rw [(hp i).1, exactNormalAut_zero_adjX]
  · rw [(hp i).2.1, exactNormalAut_zero_adjY]

end CFSG.RankThree.PartTwo.KFacts
