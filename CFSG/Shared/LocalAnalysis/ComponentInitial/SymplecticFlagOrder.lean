module

public import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagData
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder

namespace CFSG.Quasithin.F134.Sp4
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
open SymplecticFlag
open Submodule
variable {K : Type} [Field K] [CharP K 2] [Finite K]

public theorem isSylowTwoOf_unipotent :
    CFSG.QuasithinUnique.IsSylowTwoOf (unipotent 2 K) (⊤ : Subgroup (StatedSp 2 K)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS⟩ := exists_sylow_unipotent (K := K) 2 2
  refine ⟨le_top, hS ▸ S.isPGroup, ?_⟩
  rw [← Subgroup.relIndex, Subgroup.relIndex_top_right, ← hS]
  exact S.not_dvd_index

end CFSG.Quasithin.F134.Sp4

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial

public theorem unipotent_isSylowTwoOf_top {K : Type} [Field K] [Finite K] [CharP K 2] :
    CFSG.QuasithinUnique.IsSylowTwoOf (SymplecticFlag.unipotent 2 K) ⊤ := by
  obtain ⟨P, hP⟩ := SymplecticFlag.exists_sylow_unipotent (K := K) 2 2
  have hPcoe : (P : Subgroup (StatedSp 2 K)) = SymplecticFlag.unipotent 2 K := hP
  refine ⟨le_top, ?_, ?_⟩
  · rw [← hPcoe]
    exact P.isPGroup
  · rw [show ((SymplecticFlag.unipotent 2 K).subgroupOf ⊤).index
        = (SymplecticFlag.unipotent 2 K).index from Subgroup.relIndex_top_right _,
      ← hPcoe]
    exact P.not_dvd_index

end CFSG.LocalAnalysis.RankThreeUC.S15
