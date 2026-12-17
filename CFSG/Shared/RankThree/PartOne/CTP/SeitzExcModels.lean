module

public import CFSG.Blueprint.Catalog
public import CFSG.RankThree.PartOne.Census3.Interface
import CFSG.RankThree.PartOne.CTP.SeitzExcModels
import CFSG.Sporadic.Schreier.TitsOuter

namespace CFSG.LocalAnalysis.UniquenessCase.UC6.TitsAut
open Subgroup
open CFSG.Sporadic.Schreier.Tits
open CFSG.RankThree.PartOne.Census3 (IsoLie)
open CFSG.Blueprint (LieModel)

public theorem isoLie_of_lieModel {X : Type} [Group X] (h : LieModel X .Tits 0 2 1) : IsoLie X .tits := by
  have hv : TauCeti.LieTypeIndex.tits.Valid := by simp
  refine ⟨hv, ?_⟩
  obtain ⟨e₁⟩ := titsModelEquiv X 2 1 (CFSG.Blueprint.LieModel.reeTitsModel h (by decide)).2
  have hT : CFSG.Blueprint.ReeTitsModel (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group .Tits 2 1 :=
    CFSG.RankThree.PartOne.CTP.reeTitsModel_tits ⟨hv, ⟨MulEquiv.refl _⟩⟩
  obtain ⟨e₂⟩ := titsModelEquiv _ 2 1 hT
  exact ⟨e₁.trans e₂.symm⟩

end CFSG.LocalAnalysis.UniquenessCase.UC6.TitsAut
