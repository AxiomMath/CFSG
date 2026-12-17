module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection2.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_4
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_5
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_6
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 3: basic notation

This file records the book-facing vocabulary for Peterfalvi, Section 3,
`TI-Subsets with Cyclic Normalizers`.

No BG results are imported here.
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section3

universe u

@[expose] public def cyclicTISet {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) : Set G :=
  (W : Set G) \ ((W1 : Set G) ∪ (W2 : Set G))

@[expose] public def cyclicTISetSubgroup {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) : Set W :=
  {x : W | (x : G) ∈ cyclicTISet W1 W2 W}

public theorem cyclicTISet_subset {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) :
    cyclicTISet W1 W2 W ⊆ (W : Set G) := by
  intro g hg
  exact hg.1

public theorem cyclicTISet_not_mem_left {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) {g : G} (hg : g ∈ cyclicTISet W1 W2 W) :
    g ∉ (W1 : Set G) := by
  intro hg1
  exact hg.2 <| Or.inl hg1

public theorem cyclicTISet_not_mem_right {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) {g : G} (hg : g ∈ cyclicTISet W1 W2 W) :
    g ∉ (W2 : Set G) := by
  intro hg2
  exact hg.2 <| Or.inr hg2

public theorem cyclicTISet_mem_iff {G : Type u} [Group G]
    (W1 W2 W : Subgroup G) {g : G} :
    g ∈ cyclicTISet W1 W2 W ↔ g ∈ (W : Set G) ∧ g ∉ (W1 : Set G) ∧ g ∉ (W2 : Set G) := by
  constructor
  · intro hg
    exact ⟨hg.1, by
      constructor
      · exact cyclicTISet_not_mem_left W1 W2 W hg
      · exact cyclicTISet_not_mem_right W1 W2 W hg⟩
  · intro hg
    exact ⟨hg.1, by
      intro hmem
      rcases hmem with hmem | hmem
      · exact hg.2.1 hmem
      · exact hg.2.2 hmem⟩

@[expose] public def isCyclicTIHypothesis {G : Type u} [Group G] [Finite G]
    (W1 W2 W : Subgroup G) : Prop :=
  W1 ≤ W ∧ W2 ≤ W ∧
    Section2.IsInternalDirectProduct W W1 W2 ∧
    IsCyclic W ∧ Odd (Nat.card W) ∧
    Nat.card W1 ≠ 1 ∧ Nat.card W2 ≠ 1 ∧
    Section2.IsTISubsetWithNormalizer (cyclicTISet W1 W2 W) W

@[expose] public def IsCFLinearIsometry
    {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (T : Section1.ClassFunction H →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  ∀ α β, Section1.IsClassFunction α → Section1.IsClassFunction β →
    Section1.scalarProduct G (T α) (T β) = Section1.scalarProduct H α β

@[expose] public def MapsVirtualCharacters
    {G H : Type u} [Group G] [Group H]
    (T : Section1.ClassFunction H →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  ∀ α : Section1.ClassFunction H, Theory.Character.IsVirtualCharacter α →
    Theory.Character.IsVirtualCharacter (T α)

@[expose] public def MapsClassFunctions
    {G H : Type u} [Group G] [Group H]
    (T : Section1.ClassFunction H →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  ∀ α : Section1.ClassFunction H, Section1.IsClassFunction α →
    Section1.IsClassFunction (T α)

@[expose] public def classFunctionImage
    {G H : Type u} [Group G] [Group H]
    (T : Section1.ClassFunction H →ₗ[ℂ] Section1.ClassFunction G) :
    Set (Section1.ClassFunction G) :=
  Set.range (fun α : {α : Section1.ClassFunction H // Section1.IsClassFunction α} =>
    T α.1)

@[expose] public def AgreesOnCyclicTISet
    {G : Type u} [Group G]
    (W1 W2 W : Subgroup G)
    (T : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  ∀ α : Section1.ClassFunction W, Section1.IsClassFunction α →
    ∀ x : G, (hx : x ∈ cyclicTISet W1 W2 W) →
    T α x = α ⟨x, cyclicTISet_subset W1 W2 W hx⟩

@[expose] public def VanishesOn {G : Type u} [Group G]
    (χ : Section1.ClassFunction G) (A : Set G) : Prop :=
  ∀ g : G, g ∈ A → χ g = 0

/-- The map package in Peterfalvi Theorem (3.2), shared by the later
numbered hypotheses and the theorem's proof. -/
@[expose] public def theorem_3_2_map_statement
    {G : Type u} [Group G] [Finite G]
    (W1 W2 W : Subgroup G)
    (σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  IsCFLinearIsometry σ ∧
    MapsVirtualCharacters σ ∧
    (∀ α : Section1.ClassFunction W,
      Section2.CFOn W (cyclicTISet W1 W2 W) α →
        σ α = Section1.inducedCF W α) ∧
    MapsClassFunctions σ ∧
    σ (Section1.principalCharacter W) = Section1.principalCharacter G ∧
    AgreesOnCyclicTISet W1 W2 W σ ∧
    ∀ χ : Section1.ClassFunction G,
      Section1.IsIrreducibleCharacterOnGroup χ →
        χ ∉ classFunctionImage σ →
          VanishesOn χ (cyclicTISet W1 W2 W)

@[expose] public def IsSignedIrreducibleCharacter
    {G : Type u} [Group G] [Finite G] (χ : Section1.ClassFunction G) : Prop :=
  ∃ ε : ℂ, Section1.IsSign ε ∧
    ∃ μ : Section1.ClassFunction G, Section1.IsIrreducibleCharacterOnGroup μ ∧
      χ = ε • μ

@[expose] public def IsBasisForCFOn
    {G : Type u} [Group G] [Finite G] (W : Subgroup G) (A : Set G)
    {ι : Type*} [Fintype ι] (φ : ι → Section1.ClassFunction W) : Prop :=
  (∀ i, Section2.CFOn W A (φ i)) ∧
    LinearIndependent ℂ φ ∧
    ∀ ψ : Section1.ClassFunction W, Section2.CFOn W A ψ →
      ∃ c : ι → ℂ, ψ = ∑ i, c i • φ i

@[expose] public def IsOrthonormalDoubleFamily
    {G : Type u} [Group G] [Finite G]
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (χ : I → J → Section1.ClassFunction G) : Prop :=
  ∀ p q : I × J,
    Section1.scalarProduct G (χ p.1 p.2) (χ q.1 q.2) =
      if p = q then 1 else 0

public theorem isOrthonormalDoubleFamily_apply
    {G : Type u} [Group G] [Finite G]
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    {χ : I → J → Section1.ClassFunction G}
    (hχ : IsOrthonormalDoubleFamily χ) (p q : I × J) :
    Section1.scalarProduct G (χ p.1 p.2) (χ q.1 q.2) =
      if p = q then 1 else 0 :=
  hχ p q

public structure OmegaSystem
    {G : Type u} [Group G] [Finite G]
    (W1 W2 W : Subgroup G)
    (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (i0 : I) (j0 : J)
    (ω : I → J → Section1.ClassFunction W) : Prop where
  card_left : Fintype.card I = Nat.card W1
  card_right : Fintype.card J = Nat.card W2
  principal : ω i0 j0 = Section1.principalCharacter W
  left_kernel : ∀ i, Section1.subgroupInKernel' (ω i j0) (W2.subgroupOf W)
  right_kernel : ∀ j, Section1.subgroupInKernel' (ω i0 j) (W1.subgroupOf W)
  left_kernel_exact :
    ∀ χ : Section1.ClassFunction W,
      Section1.IsIrreducibleCharacterOnGroup χ →
        (Section1.subgroupInKernel' χ (W2.subgroupOf W) ↔ ∃ i, χ = ω i j0)
  right_kernel_exact :
    ∀ χ : Section1.ClassFunction W,
      Section1.IsIrreducibleCharacterOnGroup χ →
        (Section1.subgroupInKernel' χ (W1.subgroupOf W) ↔ ∃ j, χ = ω i0 j)
  product : ∀ i j x, ω i j x = ω i j0 x * ω i0 j x
  degree_one : ∀ i j, Section1.degree (ω i j) = 1
  is_class : ∀ i j, Section1.IsClassFunction (ω i j)
  irreducible : ∀ i j, Section1.IsIrreducibleCharacterOnGroup (ω i j)
  orthonormal : IsOrthonormalDoubleFamily ω
  pairwise_eq : ∀ {i i' j j'}, ω i j = ω i' j' → i = i' ∧ j = j'
  all_irreducibles :
    ∀ χ : Section1.ClassFunction W,
      Section1.IsIrreducibleCharacterOnGroup χ → ∃ i j, χ = ω i j

@[expose] public def alphaIJ
    {G : Type u} [Group G] (W : Subgroup G)
    {I J : Type*} (i0 : I) (j0 : J)
    (ω : I → J → Section1.ClassFunction W) (i : I) (j : J) :
    Section1.ClassFunction W :=
  Section1.principalCharacter W - ω i j0 - ω i0 j + ω i j

end CFSG.Section3

end

namespace CFSG.Section13
universe u

public theorem section13_theorem_3_2_map_statement_swap
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 : Subgroup G}
    {σ : Section1.ClassFunction W →ₗ[ℂ] Section1.ClassFunction G}
    (hσ : Section3.theorem_3_2_map_statement W1 W2 W σ) :
    Section3.theorem_3_2_map_statement W2 W1 W σ := by
  rcases hσ with ⟨hiso, hvirt, hind, hclass, hprin, hagree, hvanish⟩
  refine ⟨hiso, hvirt, ?_, hclass, hprin, ?_, ?_⟩
  · intro α hα
    exact hind α (by simpa [Section3.cyclicTISet, Set.union_comm] using hα)
  · intro α hα x hx
    simpa [Section3.cyclicTISet, Set.union_comm] using hagree α hα x (by
      simpa [Section3.cyclicTISet, Set.union_comm] using hx)
  · intro χ hχ hχnot
    simpa [Section3.VanishesOn, Section3.cyclicTISet, Set.union_comm] using
      hvanish χ hχ hχnot

end CFSG.Section13

namespace CFSG.Section3
universe u

public theorem scalarProduct_signed_irreducible_ne_zero_iff
    {G : Type u} [Group G] [Finite G]
    {χ ψ : Section1.ClassFunction G}
    (hχ : IsSignedIrreducibleCharacter χ)
    (hψ : Section1.IsIrreducibleCharacterOnGroup ψ) :
    Section1.scalarProduct G χ ψ ≠ 0 ↔
      ∃ ε : ℂ, Section1.IsSign ε ∧ χ = ε • ψ := by
  rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
  have hμ_book := Section1.isBookIrreducibleCharacter_of_isIrreducibleCharacterOnGroup hμ
  have hψ_book := Section1.isBookIrreducibleCharacter_of_isIrreducibleCharacterOnGroup hψ
  constructor
  · intro hsp
    by_cases hμψ : μ = ψ
    · exact ⟨ε, hε, by simp [hμψ]⟩
    · have hzeroμ : Section1.scalarProduct G μ ψ = 0 := by
        exact Section1.scalarProduct_isBookIrreducible_ne μ ψ hμ_book hψ_book hμψ
      have hzero :
          Section1.scalarProduct G (ε • μ) ψ = 0 := by
        rw [Section1.scalarProduct_smul_left, hzeroμ]
        simp
      exact (hsp hzero).elim
  · rintro ⟨ε', hε', hEq⟩
    rcases hε' with rfl | rfl
    · have hself : Section1.scalarProduct G ψ ψ = (1 : ℂ) := by
        simpa [Section1.IsIrreducibleCharacter] using
          (Section1.isBookIrreducibleCharacter_of_isIrreducibleCharacterOnGroup hψ).2
      have hneq_zero : (ε : ℂ) ≠ 0 := by
        rcases hε with rfl | rfl <;> norm_num
      rw [hEq, Section1.scalarProduct_smul_left, hself]
      norm_num
    · have hself : Section1.scalarProduct G ψ ψ = (1 : ℂ) := by
        simpa [Section1.IsIrreducibleCharacter] using
          (Section1.isBookIrreducibleCharacter_of_isIrreducibleCharacterOnGroup hψ).2
      have hneq_zero : (-1 : ℂ) ≠ 0 := by norm_num
      rw [hEq, Section1.scalarProduct_smul_left, hself]
      exact mul_ne_zero hneq_zero one_ne_zero

end CFSG.Section3

namespace CFSG.Section4
universe u

public theorem signed_irreducible_eq_sign_smul_of_scalarProduct_ne_zero_pf41
    {X : Type u} [Group X] [Finite X]
    {X1 Y1 : Section1.ClassFunction X}
    (hX1 : Section3.IsSignedIrreducibleCharacter X1)
    (hY1 : Section3.IsSignedIrreducibleCharacter Y1)
    (hXY : Section1.scalarProduct X X1 Y1 ≠ 0) :
    ∃ ε : ℂ, Section1.IsSign ε ∧ X1 = ε • Y1 := by
  rcases hY1 with ⟨δ, hδ, ψ, hψ, rfl⟩
  have hXψ : Section1.scalarProduct X X1 ψ ≠ 0 := by
    intro hzero
    apply hXY
    rw [Section1.scalarProduct_smul_right, hzero]
    simp
  rcases (Section3.scalarProduct_signed_irreducible_ne_zero_iff hX1 hψ).1 hXψ with
    ⟨ε, hε, hEq⟩
  rcases hδ with rfl | rfl
  · exact ⟨ε, hε, by simpa using hEq⟩
  · refine ⟨-ε, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> simp [Section1.IsSign]
    · simpa [smul_smul] using hEq

end CFSG.Section4
