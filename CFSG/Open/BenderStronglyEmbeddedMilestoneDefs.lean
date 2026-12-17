module

public import CFSG.Open.FusionDefs

public section

namespace CFSG.Open

open CFSG.Open

open scoped MatrixGroups

@[expose] def fusionBenderBorel (G : Type*) [Group G] (q k : ℕ) : Prop :=
  ∀ Q : Sylow 2 G,
    fusionStronglyEmbedded (Subgroup.normalizer ((Q : Subgroup G) : Set G)) ∧
    (∃ D : Subgroup G, IsCyclic D ∧ Odd (Nat.card D) ∧ (Q : Subgroup G) ⊓ D = ⊥ ∧
      (Q : Subgroup G) ⊔ D = Subgroup.normalizer ((Q : Subgroup G) : Set G)) ∧
    (∀ z ∈ Subgroup.center (Q : Subgroup G), z ^ 2 = 1) ∧
    Nat.card (Subgroup.center (Q : Subgroup G)) = q ∧
    Nat.card (Q : Subgroup G) = q ^ k

end CFSG.Open

end

namespace CFSG.CGT.PushingUpLit.T2KSW
open CFSG.Open
open scoped MatrixGroups commutatorElement

public theorem false_of_fusionBenderBorel_of_abelian {K : Type*} [Group K] {q k : ℕ}
    (hB : fusionBenderBorel K q k) (hq : 2 ≤ q) (hk : 2 ≤ k) (Q : Sylow 2 K)
    (hQ : ∀ a ∈ (Q : Subgroup K), ∀ b ∈ (Q : Subgroup K), a * b = b * a) : False := by
  obtain ⟨-, -, -, hZ, hcard⟩ := hB Q
  have hcenter : Subgroup.center (Q : Subgroup K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (hQ _ y.2 _ x.2)
  rw [hcenter, Subgroup.card_top, hcard] at hZ
  have hlt : q < q ^ k :=
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end CFSG.CGT.PushingUpLit.T2KSW
