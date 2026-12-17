module

public import CFSG.GH74.GLS.Classes
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.Adapters.ProjectiveSpecialLinear

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.P85
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.Assembly.LowTwoRank
open scoped commutatorElement MatrixGroups

public theorem quot_center_equiv_psl {A : Type} [Group A] {r : ℕ} (hA : HasSL2Model A (fun q => q = r)) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = r ∧
      Nonempty (A ⧸ Subgroup.center A ≃* CFSG.GorensteinWalter.PSL2 F) := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := hA
  refine ⟨F, inferInstance, inferInstance, hF, ⟨?_⟩⟩
  let e' : SL(2, F) ≃* A := (specialLinearGroupEquivStatedSL 2 F).trans e.symm
  exact (QuotientGroup.congr (Subgroup.center SL(2, F)) (Subgroup.center A) e'
    (Subgroup.map_center_eq e')).symm

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.P85
