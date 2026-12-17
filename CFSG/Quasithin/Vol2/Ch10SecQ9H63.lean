module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7aResidual
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X6ResidualG2
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Defs_2

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecB.Rank2

open Matrix CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.QuasithinUnique CFSG.QuasithinUnique.Setup.X7a CFSG.QuasithinUnique.Setup.X6
open CFSG.Quasithin (IsPSL IsSL3 IsPSp4 IsG2)

variable {K : Type} [Field K]

theorem exists_residualOvergroupsAt
    {Y : Type} [Group Y] [Finite Y] {f : ℕ} (hf : 1 ≤ f)
    (htype : IsPSL 3 2 f Y ∨ IsSL3 (2 ^ f) Y ∨ IsPSp4 2 f Y ∨ IsG2 2 f Y) {U : Subgroup Y}
    (hU : IsSylowTwoOf U ⊤) : ∃ P : Fin 2 → Subgroup Y, ResidualOvergroupsAt Y U P := by
  rcases htype with h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := even_rank_two_residual_linear h hU
    exact ⟨_, hP⟩
  · obtain ⟨K, _, _, hK, ⟨φ⟩⟩ := h
    have : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
    obtain ⟨φ', -, hres⟩ := (QA12.residualOvergroupsAt_sl3 ⟨f, hK⟩).exists_iso_of_isSylow
      (φ.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 3 K).symm)
      SBc7.isSylowTwoOf_unitriangular_three hU
    exact ⟨_, hres⟩
  · obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := even_rank_two_residual_symplectic h hU
    exact ⟨_, hP⟩
  · obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := even_rank_two_residual_G2 h hU
    exact ⟨_, hP⟩

end CFSG.Quasithin.Vol2.Ch10.SecB.Rank2
