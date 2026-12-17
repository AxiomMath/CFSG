module

public import CFSG.Quasithin.MS93.SkHyp
import CFSG.Quasithin.MS93.Sec2Basic

namespace CFSG.Quasithin.MS93.S38G
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open CFSG.Quasithin.MS93
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G}

public theorem _root_.CFSG.Quasithin.MS93.S310.finite_stab_of_isMVtx (h : PUHyp M T L) {γ : Vtx (puAmalgam h.le)} (hγ : IsMVtx _ γ) :
    Finite ↥(stab (puAmalgam h.le) γ) := by
  obtain ⟨g, rfl⟩ := exists_eq_smul_baseA _ hγ
  rw [PU.stab_smul, puAmalgam.stab_baseA]
  have : Finite ↥(imM h.le M) := Finite.of_surjective _
    (Subgroup.equivMapOfInjective _ _ (puAmalgam h.le).ofA_injective).surjective
  exact Finite.of_surjective _
    (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).surjective

end CFSG.Quasithin.MS93.S38G
