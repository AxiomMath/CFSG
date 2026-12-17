module

public import CFSG.Quasithin.Background.HMathieuStatements
public import CFSG.Quasithin.H13.StatementsCh7
import CFSG.Quasithin.Vol2.Ch7Setup

namespace CFSG.Quasithin.H13
open CFSG.Open
open CFSG.Quasithin.H
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isOver_autI {T L I : Subgroup G} (hV : IsElemAbelian 2 (fsuV T I))
    (hNM : Subgroup.normalizer (fsuV T I : Set G) ≤ fsuM T L) :
    Mathieu.IsOver (autI hV (fsuL0 T L)) (autI hV ⊤) :=
  ⟨autI_fsuL0_le hV, autI_top_le_normalizer hV hNM⟩

end CFSG.Quasithin.H13
