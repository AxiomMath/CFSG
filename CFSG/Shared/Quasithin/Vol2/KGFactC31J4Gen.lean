module

public import CFSG.Quasithin.Vol2.KGFactC31EBasis
public import CFSG.Quasithin.Vol2.KGFactC31Ident
import CFSG.Quasithin.Vol2.KGFactC31J4Gen

namespace CFSG.SectionRank.QTK.Insp443
open Subgroup
open CFSG.Open
open CFSG.Quasithin
open CFSG.Quasithin.KGC31
open scoped IsMulCommutative Matrix

public theorem pCoreOf_eq_of_refData {Γ : Type} [Group Γ] [Finite Γ] {k : ℕ} {v : Fin k → Γ}
    (hv : EBasis v) {H : Subgroup Γ} (hd : RefData (eSub hv) H) (hE2 : IsPGroup 2 ↥(eSub hv))
    (hH2 : ¬ IsPGroup 2 ↥H) : pCoreOf 2 H = eSub hv :=
  pCoreOf_eq_of_max hd.le hd.norm hE2 hd.simple hH2

end CFSG.SectionRank.QTK.Insp443
