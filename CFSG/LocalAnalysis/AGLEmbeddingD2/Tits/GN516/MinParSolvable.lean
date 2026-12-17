module

public import CFSG.Quasithin.Background.B6Basic
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.Shared.FeitThompson.OddOrderTheorem_12

public section

namespace CFSG.AGLEmbeddingD2.Tits.GN516

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

section Map

variable {G : Type} [Group G] [Finite G]

theorem isSolvable_of_minParabolic_of_map {K S M : Subgroup G} (hmin : MinParabolic K S M)
    {Q : Type*} [Group Q] (π : G →* Q) (hsolv : Group.IsSolvable ↥(K.map π))
    (hne : K.map π ≠ S.map π) : Group.IsSolvable ↥K := by
  have hYH : K ⊓ π.ker ≤ K := inf_le_left
  have hYn : K ≤ Subgroup.normalizer ((K ⊓ π.ker : Subgroup G) : Set G) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨K.mul_mem (K.mul_mem hh hx1) (K.inv_mem hh), π.normal_ker.conj_mem x hx2 h⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨?_, ?_⟩
      · have := K.mul_mem (K.mul_mem (K.inv_mem hh) hx1) hh
        simpa [mul_assoc] using this
      · have := π.normal_ker.conj_mem _ hx2 h⁻¹
        simpa [mul_assoc] using this
  rcases hmin.le_kerIn_or_twoResidual_le hYH hYn with hY | hY
  · have hJ := isSolvable_kerIn hmin
    let g : ↥K →* ↥(K.map π) := (π.comp K.subtype).codRestrict _ (fun h => ⟨h, h.2, rfl⟩)
    let f : ↥(kerIn M K) →* ↥K := Subgroup.inclusion hmin.kerIn_le_H
    refine Group.isSolvable_of_ker_le_range f g fun h hh => ?_
    have h1 : π (h : G) = 1 := congrArg Subtype.val hh
    exact ⟨⟨h, hY ⟨h.2, h1⟩⟩, rfl⟩
  · exfalso
    apply hne
    apply le_antisymm
    · rw [← sup_twoResidual_eq hmin.isSylow, Subgroup.map_sup]
      refine sup_le le_rfl ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [show π x = 1 from (hY hx).2]
      exact Subgroup.one_mem _
    · exact Subgroup.map_mono hmin.isSylow.1

end Map

end CFSG.AGLEmbeddingD2.Tits.GN516
