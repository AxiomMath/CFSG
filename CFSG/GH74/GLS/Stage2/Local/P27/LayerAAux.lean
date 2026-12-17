module

public import CFSG.GH74.GLS.Stage1.Thm6.Prod.Transport

public section

namespace CFSG.GH74.GLS.Stage2.Local.P27

open Subgroup CFSG.GH74.GLS CFSG.GH74.GLS.Stage2.Local

variable {G : Type} [Group G]

theorem RC_conj_mem [Finite G] {z : G} {S : Subgroup G} (hSC : S ≤ Cen z) :
    ∀ s ∈ S, ∀ r ∈ RC S z, s * r * s⁻¹ ∈ RC S z := by
  intro s hs r hr
  refine ⟨S.mul_mem (S.mul_mem hs hr.1) (S.inv_mem hs), ?_⟩
  exact (CFSG.GH74.GLS.Stage1.Thm6.Prod.LC_normal z).conj_mem ⟨r, hSC hr.1⟩ hr.2 ⟨s, hSC hs⟩

end CFSG.GH74.GLS.Stage2.Local.P27
