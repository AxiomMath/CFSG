module

public import CFSG.Open.GLADefs

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def IsPPlane (p : ℕ) (D : Subgroup G) : Prop :=
  IsElemAbelian p D ∧ Nat.card D = p ^ 2

@[expose] def IsNoncyclicElemAbelianIn (p : ℕ) (X E : Subgroup G) : Prop :=
  E ≤ X ∧ IsElemAbelian p E ∧ ¬ IsCyclic E

@[expose] def IsConnectingStep (p : ℕ) (X A B : Subgroup G) : Prop :=
  IsNoncyclicElemAbelianIn p X A ∧ IsNoncyclicElemAbelianIn p X B ∧
    A ≤ Subgroup.centralizer (B : Set G)

@[expose] def IsTwoConnectedIn (p : ℕ) (X E E' : Subgroup G) : Prop :=
  IsNoncyclicElemAbelianIn p X E ∧ IsNoncyclicElemAbelianIn p X E' ∧
    Relation.ReflTransGen (IsConnectingStep p X) E E'

@[expose] def IsBOneMax [Finite G] (p : ℕ) (B : Subgroup G) : Prop :=
  GLAIsBmax p B ∧ ∃ D : Subgroup G, D ≤ B ∧ IsPPlane p D ∧ Even (Nat.card (GLADelta p D))

@[expose] def IsBZeroMax [Finite G] (p : ℕ) (B : Subgroup G) : Prop :=
  GLAIsBmax p B ∧ ∃ D : Subgroup G, D ≤ B ∧ IsPPlane p D ∧
    ((3 < p → Even (Nat.card (GLADelta p D))) ∧
      (p = 3 → Even (Nat.card (⁅GLADelta p D, B⁆ : Subgroup G))))

@[expose] def IsStronglyLocallyOneBalanced (p : ℕ) (B : Subgroup G) (b : G) (L : Subgroup G) :
    Prop :=
  ∀ S : Subgroup G, S ≤ Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({b} : Set G) →
    Nat.Coprime p (Nat.card S) →
    B ⊓ Subgroup.normalizer (L : Set G) ≤ Subgroup.normalizer (S : Set G) →
      ⁅L, S⁆ ≤ GLAPPrimeCoreOf p L

@[expose] noncomputable def lambdaOf (p : ℕ) (B : Subgroup G) (b : G) : Subgroup G :=
  sSup {L | GLAPComponent p (Subgroup.centralizer ({b} : Set G)) L ∧
    ¬ IsStronglyLocallyOneBalanced p B b L}

@[expose] noncomputable def lambdaStar (p : ℕ) (B : Subgroup G) (b : G) : Subgroup G :=
  lambdaOf p B b ⊔ GLAPPrimeCoreOf p (Subgroup.centralizer ({b} : Set G)) ⊔
    GLAPPrimeCoreOf p (Subgroup.centralizer (B : Set G))

@[expose] noncomputable def lambdaStarGroup (p : ℕ) (B : Subgroup G) : Subgroup G :=
  ⨆ (b : G) (_ : b ∈ B) (_ : b ≠ 1), lambdaStar p B b

end CFSG.LocalAnalysis.GLTheoremB

end

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.chev_conj_mem_glaPPrimeCoreOf {p : ℕ} {A : Subgroup G} {a n : G} (ha : a ∈ A)
    (hn : n ∈ GLAPPrimeCoreOf p A) : a * n * a⁻¹ ∈ GLAPPrimeCoreOf p A := by
  obtain ⟨hnA, hn'⟩ := LocalAnalysis.GLTheoremA.S11.basic_mem_glaPPrimeCoreOf.1 hn
  refine LocalAnalysis.GLTheoremA.S11.basic_mem_glaPPrimeCoreOf.2 ⟨A.mul_mem (A.mul_mem ha hnA) (A.inv_mem ha), ?_⟩
  have := (GLAPPrimeCore.normal p ↥A).conj_mem _ hn' ⟨a, ha⟩
  exact this

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem glaPPrimeCoreOf_le {p : ℕ} (A : Subgroup G) : GLAPPrimeCoreOf p A ≤ A := by
  intro g hg
  exact (LocalAnalysis.GLTheoremA.S11.basic_mem_glaPPrimeCoreOf.1 hg).1

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem ia_layer_eq {p : ℕ} {Y J : Subgroup G} (hJ : GLAPComponent p Y J)
    (huniq : ∀ J' : Subgroup G, GLAPComponent p Y J' → J' = J) : GLAPLayer p Y = J :=
  le_antisymm (sSup_le fun L hL => (huniq L hL).le) (le_sSup hJ)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
