module

public import CFSG.Open.BenderStronglyEmbeddedMilestoneDefs
import CFSG.Adapters.QiuzhenLegacy.BenderSuzuki.BenderLinearBorel
import CFSG.Adapters.QiuzhenLegacy.BenderSuzuki.BenderSuzukiBorel
import CFSG.StronglyEmbedded.BenderUnitaryBorel

namespace CFSG.Quasithin.H13.U3
open Subgroup
open CFSG.Open
open scoped MatrixGroups

public theorem exists_fusionBenderBorel {G : Type*} [Group G] [Finite G] (h : fusionIsBenderGroup G) :
    ∃ q k : ℕ, fusionBenderBorel G q k := by
  rcases h with ⟨f, hf, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩
  · have : Finite PSL(2, GaloisField 2 f) := Finite.of_equiv G e.toEquiv
    exact ⟨_, _, (bender_psl2_borel_full f hf).map_mulEquiv e.symm⟩
  · have : Finite (PSU3 2 f) := Finite.of_equiv G e.toEquiv
    exact ⟨_, _, (bender_psu3_borel_full f hf).map_mulEquiv e.symm⟩
  · have : Finite (Sz a) := Finite.of_equiv G e.toEquiv
    exact ⟨_, _, (bender_suzuki_borel_full a ha).map_mulEquiv e.symm⟩

end CFSG.Quasithin.H13.U3

namespace CFSG.ComponentClassification.AS76b
open Subgroup
open CFSG.Open
open scoped MatrixGroups

public theorem exists_fusionBenderBorel {X : Type} [Group X] [Finite X] (h : fusionIsBenderGroup X) :
    ∃ q k : ℕ, fusionBenderBorel X q k := by
  rcases h with ⟨f, hf, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩ | ⟨a, ha, ⟨e⟩⟩
  · have : Finite PSL(2, GaloisField 2 f) := Finite.of_equiv _ e.toEquiv
    exact ⟨_, _, (Open.bender_psl2_borel_full
      f hf).map_mulEquiv e.symm⟩
  · have : Finite (PSU3 2 f) := Finite.of_equiv _ e.toEquiv
    exact ⟨_, _, (CFSG.Open.bender_psu3_borel_full
      f hf).map_mulEquiv e.symm⟩
  · have : Finite (Sz a) := Finite.of_equiv _ e.toEquiv
    exact ⟨_, _, (CFSG.Open.bender_suzuki_borel_full
      a ha).map_mulEquiv e.symm⟩

end CFSG.ComponentClassification.AS76b
