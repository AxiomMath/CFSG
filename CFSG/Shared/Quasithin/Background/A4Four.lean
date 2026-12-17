module

public import CFSG.Quasithin.Background.A4Four
public import CFSG.Quasithin.Background.F1Models

namespace CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs
open CFSG.Open
open CFSG.Quasithin
open Equiv
variable {G : Type} [Group G]

public theorem epi_of_otwo {X : Subgroup G} (he : Nonempty (OTwoQuot X ≃* Equiv.Perm (Fin 5))) :
    ∃ Ψ : ↥X →* Perm (Fin 5), Function.Surjective Ψ ∧ Ψ.ker = (pCoreOf 2 X).subgroupOf X := by
  obtain ⟨e⟩ := he
  have hsub : (pCoreOf 2 X).subgroupOf X = CFSG.Open.pCore 2 ↥X := by
    unfold pCoreOf
    exact Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥X)),
    e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  rw [hsub]
  ext x
  rw [MonoidHom.mem_ker]
  show e (QuotientGroup.mk x) = 1 ↔ x ∈ CFSG.Open.pCore 2 ↥X
  rw [← map_one e, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff x

end CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs
