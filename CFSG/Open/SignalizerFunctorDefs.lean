module

public import CFSG.Open.Defs
public import CFSG.GroupTheory.Fitting.WholeGroupConstruction

public section

namespace CFSG.Open

@[expose] def signalizerFixedSubgroup {X : Type*} [Group X] (f : MulAut X) : Subgroup X where
  carrier := {x | f x = x}
  one_mem' := map_one f
  mul_mem' := by
    intro x y hx hy
    change f (x * y) = x * y
    rw [map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change f x⁻¹ = x⁻¹
    rw [map_inv, hx]

@[expose] def signalizerGeneralizedFitting (X : Type*) [Group X] : Subgroup X :=
  CFSG.WholeGroup.fstarOf (CFSG.WholeGroup.layerOf fun L : Subgroup X => IsComponentOf L ⊤)

theorem signalizerGeneralizedFitting.eq_sup (X : Type*) [Group X] :
    signalizerGeneralizedFitting X = sSup {N : Subgroup X | N.Normal ∧ Group.IsNilpotent N} ⊔
      sSup {L : Subgroup X | IsComponentOf L ⊤} :=
  rfl

attribute [eqns signalizerGeneralizedFitting.eq_sup] signalizerGeneralizedFitting

@[expose] def signalizerNearSimpleModel (p : ℕ) (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 p)) ∨
  Nonempty (X ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 3 p)) ∨
  (∃ n : ℕ, p = 2 * n + 1 ∧ Nonempty (X ≃* Sz n)) ∨
  Nonempty (X ≃* PSU3 2 p)

@[expose] def signalizerNearPSolvable (p : ℕ) (X : Type*) [Group X] : Prop :=
  Nat.Coprime p (Nat.card X) ∧
    ∀ (K L : Subgroup X), L ≤ K → ∀ [(L.subgroupOf K).Normal],
      IsSimpleGroup (K ⧸ L.subgroupOf K) →
      (∃ a b : K ⧸ L.subgroupOf K, a * b ≠ b * a) →
      signalizerNearSimpleModel p (K ⧸ L.subgroupOf K)

@[expose] def signalizerMcBrideHypothesisA (p : ℕ) (X : Type*) [Group X] [Finite X] : Prop :=
  p.Prime ∧ IsSimpleGroup X ∧ (∃ a b : X, a * b ≠ b * a) ∧
    Nat.Coprime p (Nat.card X) ∧
    (∀ P : Subgroup (MulAut X), IsPGroup p P → IsCyclic P) ∧
    (signalizerNearPSolvable p X ∨
      ∀ f : MulAut X, orderOf f = p →
        let C := signalizerFixedSubgroup f
        (∀ T : Subgroup X, T ≠ ⊥ → Group.IsSolvable T →
          ¬ C ≤ Subgroup.normalizer (T : Set X)) ∧
        (IsSimpleGroup (signalizerGeneralizedFitting C) ∧
          ∃ a b : signalizerGeneralizedFitting C, a * b ≠ b * a) ∧
        (∀ g : MulAut X, Nat.Coprime p (orderOf g) →
          (∀ x ∈ C, g x = x) → g = 1))

@[expose] def signalizerMcBrideHypothesisB {G : Type*} [Group G] [Finite G]
    (p : ℕ) (H : Subgroup G) : Prop :=
  p.Prime ∧ Nat.Coprime p (Nat.card H) ∧
    ∀ (K L : Subgroup G), K ≤ H → L ≤ K → ∀ [(L.subgroupOf K).Normal],
      IsSimpleGroup (K ⧸ L.subgroupOf K) →
      (∃ a b : K ⧸ L.subgroupOf K, a * b ≠ b * a) →
      signalizerMcBrideHypothesisA p (K ⧸ L.subgroupOf K)

end CFSG.Open

end

namespace CFSG.Quasithin.Vol2.Ch11.SecS.J4U

public theorem comap_pCore_quotient (p : ℕ) {H : Type*} [Group H] (N : Subgroup H) [N.Normal]
    (hNp : IsPGroup p N) :
    (CFSG.pCore p (H ⧸ N)).comap (QuotientGroup.mk' N) = CFSG.pCore p H := by
  apply le_antisymm
  · rw [show CFSG.pCore p H = sSup {K : Subgroup H | K.Normal ∧ IsPGroup p K} from rfl]
    refine le_sSup ⟨(CFSG.pCore_normal (G := H ⧸ N) (p := p)).comap (QuotientGroup.mk' N), ?_⟩
    refine (CFSG.pCore_isPGroup (G := H ⧸ N) (p := p)).comap_of_ker_isPGroup _ ?_
    rwa [QuotientGroup.ker_mk']
  · rw [← Subgroup.map_le_iff_le_comap,
      show CFSG.pCore p (H ⧸ N) = sSup {K : Subgroup (H ⧸ N) | K.Normal ∧ IsPGroup p K} from rfl]
    exact le_sSup ⟨(CFSG.pCore_normal (G := H) (p := p)).map _ (QuotientGroup.mk'_surjective N),
      (CFSG.pCore_isPGroup (G := H) (p := p)).map _⟩

end CFSG.Quasithin.Vol2.Ch11.SecS.J4U

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1SylowAux
open Subgroup
open CFSG.Open
open scoped MatrixGroups commutatorElement
variable {G : Type*} [Group G]

public theorem le_normalizer_pCoreOf (A : Subgroup G) :
    A ≤ normalizer ((pCoreOf 2 A : Subgroup G) : Set G) := by
  have : ((pCoreOf 2 A).subgroupOf A).Normal := by
    have : (pCoreOf 2 A).subgroupOf A = CFSG.pCore 2 ↥A :=
      Subgroup.comap_map_eq_self_of_injective A.subtype_injective _
    rw [this]
    exact CFSG.pCore_normal
  exact Subgroup.le_normalizer_of_normal_subgroupOf (by rintro _ ⟨x, -, rfl⟩; exact x.2)

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1SylowAux
