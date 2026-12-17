module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.A6.PSp43.Model
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.A6.PSp43

open CFSG.GH74.Exceptional CFSG.ComponentClassification.CatFactsSmall.PSp43 Subgroup

section Inj

variable {G G' : Type*} [Group G] [Group G'] {ι : G →* G'}

theorem comm_of_map {A : Subgroup G} (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    ∀ x ∈ A.map ι, ∀ y ∈ A.map ι, x * y = y * x := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← map_mul, ← map_mul, hA a ha b hb]

end Inj

section Model

variable {T : Type*} [Group T] {L : Subgroup T}

noncomputable abbrev modelHom (e : L ≃* PSp43) : L →* Equiv.Perm (Fin 45) :=
  P.subtype.comp (psiEquiv.toMonoidHom.comp e.toMonoidHom)

theorem modelHom_injective (e : L ≃* PSp43) : Function.Injective (modelHom e) :=
  P.subtype_injective.comp (psiEquiv.injective.comp e.injective)

theorem range_modelHom (e : L ≃* PSp43) : (modelHom e).range = P := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (psiEquiv (e y)).2
  · intro hx
    refine ⟨e.symm (psiEquiv.symm ⟨x, hx⟩), ?_⟩
    simp

theorem modelHom_mem (e : L ≃* PSp43) (y : L) : modelHom e y ∈ P :=
  (range_modelHom e) ▸ ⟨y, rfl⟩

theorem map_model_centralizer (e : L ≃* PSp43) (z : L) :
    (centralizer ({z} : Set L)).map (modelHom e) =
      P ⊓ centralizer ({modelHom e z} : Set (Equiv.Perm (Fin 45))) := by
  rw [ComponentInitial.map_centralizer_singleton_of_injective (modelHom_injective e), range_modelHom]

theorem card_model_centralizer (e : L ≃* PSp43) (z : L) :
    Nat.card ↥(P ⊓ centralizer ({modelHom e z} : Set (Equiv.Perm (Fin 45)))) =
      Nat.card ↥(L ⊓ centralizer ({(z : T)} : Set T)) := by
  rw [← map_model_centralizer, ← map_subtype_centralizer_eq,
    Subgroup.card_map_of_injective (modelHom_injective e),
    Subgroup.card_map_of_injective L.subtype_injective]

theorem map_comap_subtype {A : Subgroup T} (hAL : A ≤ L) :
    (A.comap L.subtype).map L.subtype = A := by
  rw [Subgroup.map_comap_eq, L.range_subtype]
  exact inf_of_le_right hAL

end Model

end CFSG.LocalAnalysis.RankThreeTheoremC.A6.PSp43
