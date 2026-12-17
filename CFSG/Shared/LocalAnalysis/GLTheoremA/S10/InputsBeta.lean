module

public import CFSG.Blueprint.Catalog
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsBeta
import CFSG.Adapters.TauCetiLieModels
import CFSG.Models.Blueprint

namespace CFSG.LocalAnalysis.GLTheoremA.T158
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremA

public theorem fixU3_lieModel {R : Type} [Group R] {k : ℕ} (hcat : catalogIs R (S10.isU3n k)) :
    CFSG.Blueprint.LieModel R .PSU 3 2 k := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := CatB.exists_lieIndex hcat
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | r
    all_goals try exact hP.elim
    have hm := lieModel_twistedA_pp 2 q hv e
    have hm' := CFSG.Models.LieModel.toBlueprint (by decide) hm
    rw [hP.1, hP.2] at hm'
    exact hm'
  | _ => exact hP.elim

end CFSG.LocalAnalysis.GLTheoremA.T158
