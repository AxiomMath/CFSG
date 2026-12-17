module

public import CFSG.LocalAnalysis.StandardType.GGSixOddIndexF4FactsRank
public import CFSG.LocalAnalysis.ComponentInitial.DerivedFixedLayer

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Universal
  CFSG.LieType.RootSystem CFSG.LieType.Chevalley CFSG.LieType.Ree

section Transport

variable {U G : Type*} [Group U] [Group G] {ψ : U →* G}

theorem ggF4_inf_centralizer_map (hψ : Function.Injective ψ) {B : Subgroup G}
    (hB : B ≤ ψ.range) (L : Subgroup U) :
    B ⊓ Subgroup.centralizer ((L.map ψ : Subgroup G) : Set G) =
      (B.comap ψ ⊓ Subgroup.centralizer (L : Set U)).map ψ := by
  ext x
  constructor
  · rintro ⟨hxB, hxC⟩
    obtain ⟨u, rfl⟩ := hB hxB
    have hxC' : ∀ y ∈ ((L.map ψ : Subgroup G) : Set G), y * ψ u = ψ u * y :=
      Subgroup.mem_centralizer_iff.mp hxC
    refine ⟨u, ⟨hxB, Subgroup.mem_centralizer_iff.mpr fun l hl => hψ ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact hxC' (ψ l) ⟨l, hl, rfl⟩
  · rintro ⟨u, ⟨huB, huC⟩, rfl⟩
    have huC' : ∀ l ∈ (L : Set U), l * u = u * l := Subgroup.mem_centralizer_iff.mp huC
    refine ⟨huB, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    rw [← map_mul, ← map_mul, huC' l hl]

end Transport

end CFSG.StandardType
