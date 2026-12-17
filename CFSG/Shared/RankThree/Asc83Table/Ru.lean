module

public import CFSG.Open.LocalVocabulary
public import CFSG.Sporadic.Schreier.RuDefs
import CFSG.RankThree.Asc83Table.Ru
import CFSG.Sporadic.Schreier.RuIso

namespace CFSG.Quasithin.H13.S126C
open CFSG.Open
open CFSG.Quasithin
open CFSG.Blueprint
open CFSG.Sporadic.RuSchreier

public theorem exists_elemAbelian_nine_ruP :
    ∃ E : Subgroup ↥ruP, IsElemAbelian 3 E ∧ Nat.card E = 9 := by
  have e : ↥ruP ≃* NativeSporadic.Ru := ruEquivP.symm
  exact A6.A6E9.exists_nine_of_mulEquiv (X := ↥ruP) (Y := NativeSporadic.Ru) e
    (exists_elemAbelian_nine_of_e9Basis (CFSG.RankThree.Asc83Table.Ru.E 0))

end CFSG.Quasithin.H13.S126C
