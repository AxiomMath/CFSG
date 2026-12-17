module

public import CFSG.LocalAnalysis.QuasithinUnique.FusionDatum

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def IsComponentIn (L H : Subgroup G) : Prop :=
  L ≤ H ∧ CFSG.IsComponent (L.subgroupOf H)

@[expose] def omegaOne (P : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ P ∧ x ^ 2 = 1}

@[expose] def LocalComponentRecognition : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T M U : Subgroup G) (z : G),
    UniqueFusionDatum T M U z → ∀ u ∈ U, u ≠ 1 →
    ¬ Subgroup.centralizer ({u} : Set G) ≤ M →
    ∀ S : Subgroup G, IsSylowTwoOf S (Subgroup.centralizer ({u} : Set G)) → U ≤ S →
    ∀ L : Subgroup G, IsComponentIn L (Subgroup.centralizer ({u} : Set G)) →
      IsSimpleGroup L ∧ (∃ a b : L, a * b ≠ b * a) ∧ fusionIsBenderGroup L ∧
      U ≤ Subgroup.normalizer (L : Set G) ∧
      U ⊓ L = omegaOne (S ⊓ L) ∧ 4 ≤ Nat.card ↥(U ⊓ L) ∧
      (U ⊓ L) ⊔ (U ⊓ Subgroup.centralizer (L : Set G)) = U ∧
      (U ⊓ L) ⊓ (U ⊓ Subgroup.centralizer (L : Set G)) = ⊥ ∧
      L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G) ≤ M ∧
      (∀ n ∈ L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G),
        ∀ c ∈ U ⊓ Subgroup.centralizer (L : Set G), n⁻¹ * c * n = c) ∧
      (∀ a ∈ U ⊓ L, ∀ b ∈ U ⊓ L, a ≠ 1 → b ≠ 1 →
        ∃ n ∈ L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G), n⁻¹ * a * n = b) ∧
      (∀ n ∈ L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G), ∀ a ∈ U ⊓ L, a ≠ 1 →
        n⁻¹ * a * n = a → ∀ x ∈ U, n⁻¹ * x * n = x) ∧
      (∃ g ∈ L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G),
        ∀ n ∈ L ⊓ Subgroup.normalizer ((U ⊓ L : Subgroup G) : Set G), ∃ k : ℕ,
          ∀ x ∈ U, n⁻¹ * x * n = (g ^ k)⁻¹ * x * g ^ k)

@[expose] def ComponentEmbeddingUnderInvolution : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T M U : Subgroup G) (z : G),
    UniqueFusionDatum T M U z → ∀ v ∈ U, v ≠ 1 →
    CFSG.oddCore (Subgroup.centralizer ({v} : Set G)) = ⊥ →
    (∀ K : Subgroup G, IsComponentIn K (Subgroup.centralizer ({v} : Set G)) →
      U ≤ Subgroup.normalizer (K : Set G)) →
    ∀ u ∈ U, ∀ L : Subgroup G,
      IsComponentIn L (Subgroup.centralizer ({v} : Set G) ⊓ Subgroup.centralizer ({u} : Set G)) →
      ∃ K : Subgroup G, IsComponentIn K (Subgroup.centralizer ({v} : Set G)) ∧ L ≤ K

end CFSG.QuasithinUnique

end

namespace CFSG.QuasithinUnique.ComponentEmbedding
open Subgroup
variable {G : Type*} [Group G]

public theorem isComponentIn_map_subtype {H : Subgroup G} {K' : Subgroup H} (hK' : CFSG.IsComponent K') :
    IsComponentIn (K'.map H.subtype) H := by
  refine ⟨map_subtype_le K', ?_⟩
  have h : (K'.map H.subtype).subgroupOf H = K' :=
    comap_map_eq_self_of_injective H.subtype_injective K'
  rwa [h]

end CFSG.QuasithinUnique.ComponentEmbedding
