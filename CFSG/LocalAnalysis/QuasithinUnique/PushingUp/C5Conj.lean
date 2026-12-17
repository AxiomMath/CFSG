module

public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesBasic
public import CFSG.Quasithin.Background.A1cTransfer

public section

namespace CFSG.QuasithinUnique.C5

open CFSG.Quasithin CFSG.Open Subgroup

variable {G : Type*} [Group G]

theorem conjSubgroup_def (A : Subgroup G) (g : G) :
    conjSubgroup A g = A.map (MulAut.conj g⁻¹).toMonoidHom := rfl

theorem conjSubgroup_inf (A B : Subgroup G) (g : G) :
    conjSubgroup (A ⊓ B) g = conjSubgroup A g ⊓ conjSubgroup B g := by
  ext x; simp [mem_conjSubgroup_iff]

theorem conjSubgroup_sup (A B : Subgroup G) (g : G) :
    conjSubgroup (A ⊔ B) g = conjSubgroup A g ⊔ conjSubgroup B g := by
  simp only [conjSubgroup_def]
  exact Subgroup.map_sup _ _ _

theorem conjSubgroup_le_iff {A B : Subgroup G} {g : G} :
    conjSubgroup A g ≤ conjSubgroup B g ↔ A ≤ B :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conj g⁻¹).injective

theorem conjSubgroup_mono {A B : Subgroup G} (h : A ≤ B) (g : G) :
    conjSubgroup A g ≤ conjSubgroup B g :=
  conjSubgroup_le_iff.mpr h

theorem conjSubgroup_eq_self {A : Subgroup G} {g : G} (hg : g ∈ normalizer (A : Set G)) :
    conjSubgroup A g = A := conjSubgroup_eq_iff_mem_normalizer.mpr hg

theorem conjSubgroup_centralizer (A : Subgroup G) (g : G) :
    conjSubgroup (centralizer (A : Set G)) g = centralizer ((conjSubgroup A g : Subgroup G) : Set G) :=
  (H13.NQCore.L3Odd.centralizer_map_equiv (MulAut.conj g⁻¹) A).symm

theorem conjSubgroup_normalizer (A : Subgroup G) (g : G) :
    conjSubgroup (normalizer (A : Set G)) g = normalizer ((conjSubgroup A g : Subgroup G) : Set G) :=
  (HSType.normalizer_map_mulEquiv (MulAut.conj g⁻¹) A).symm

theorem card_conjSubgroup [Finite G] (A : Subgroup G) (g : G) :
    Nat.card (conjSubgroup A g) = Nat.card A :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

theorem conjSubgroup_pCoreOf (p : ℕ) (A : Subgroup G) (g : G) :
    conjSubgroup (pCoreOf p A) g = pCoreOf p (conjSubgroup A g) :=
  (CFSG.QuasithinUnique.pCoreOf_map_equiv p (MulAut.conj g⁻¹) A).symm

theorem conjSubgroup_top_inv_mem (A : Subgroup G) {g : G} (hg : g ∈ normalizer (A : Set G)) :
    g⁻¹ ∈ normalizer (A : Set G) := inv_mem hg

end CFSG.QuasithinUnique.C5

end

namespace CFSG.Quasithin.S1567
open CFSG.QuasithinUnique
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem conjSubgroup_le_normalizer_conjSubgroup {H K : Subgroup G}
    (h : H ≤ Subgroup.normalizer (K : Set G)) (g : G) :
    conjSubgroup H g ≤ Subgroup.normalizer ((conjSubgroup K g : Subgroup G) : Set G) := by
  rw [← CFSG.QuasithinUnique.C5.conjSubgroup_normalizer]
  exact CFSG.QuasithinUnique.C5.conjSubgroup_mono h g

end CFSG.Quasithin.S1567
