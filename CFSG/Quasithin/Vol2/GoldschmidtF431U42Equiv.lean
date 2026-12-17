module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs

public section

namespace CFSG.Quasithin.H13.F431.U42

theorem map_mem_normalizer {G H : Type*} [Group G] [Group H] (e : G ≃* H) {D : Subgroup H}
    {n : H} (hn : n ∈ Subgroup.normalizer (D : Set H)) :
    e.symm n ∈ Subgroup.normalizer ((D.comap e.toMonoidHom : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro h
  have := hn (e h)
  simpa [Subgroup.mem_comap] using this

end CFSG.Quasithin.H13.F431.U42
