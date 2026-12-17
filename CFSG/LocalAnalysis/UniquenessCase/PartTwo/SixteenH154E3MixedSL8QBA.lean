module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup

variable {G : Type} [Group G]

theorem s16h_imgTil_preTil_inf (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (S T : Subgroup (Vtil V₀ V hV)) :
    imgTil V₀ V hV (preTil V₀ V hV S ⊓ preTil V₀ V hV T) = S ⊓ T := by
  ext q
  rw [Subgroup.mem_inf, mem_imgTil]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    constructor
    · obtain ⟨y, hy, hyS⟩ := (mem_preTil V₀ V hV S).1 hxS
      rwa [IntMod.val_injective hy] at hyS
    · obtain ⟨y, hy, hyT⟩ := (mem_preTil V₀ V hV T).1 hxT
      rwa [IntMod.val_injective hy] at hyT
  · rintro ⟨hS, hT⟩
    obtain ⟨x, rfl⟩ := mkTil_surjective V₀ V hV q
    exact ⟨x, ⟨(mem_preTil V₀ V hV S).2 ⟨x, rfl, hS⟩,
      (mem_preTil V₀ V hV T).2 ⟨x, rfl, hT⟩⟩, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
