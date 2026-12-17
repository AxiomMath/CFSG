module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.GroupTheory.ElementaryAbelianTransport

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAb_conjBy {p k : ℕ} {B : Subgroup G} (hB : IsElemAb p k B) (g : G) :
    IsElemAb p k (conjBy g B) :=
  ⟨CFSG.IsElementaryAbelian.subgroup_map hB.1 _,
    (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hB.2⟩

end CFSG.RankThree.PartTwo.Sec21.FF81
