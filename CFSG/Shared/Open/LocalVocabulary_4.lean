module

public import CFSG.Open.LocalVocabulary
public import CFSG.Quasithin.Background.A1cTransfer

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type*} [Group G]

public theorem conjSubgroup_isElemAbelian {E : Subgroup G} (hE : IsElemAbelian 2 E) (g : G) :
    IsElemAbelian 2 (conjSubgroup E g) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨e1, he1, h1⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨e2, he2, h2⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    show (a : G) * b = b * a
    rw [← h1, ← h2, ← map_mul, ← map_mul, elemAbelian_comm hE _ he1 _ he2]
  · obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, hE.2 e he, map_one]

end CFSG.Quasithin
