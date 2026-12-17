module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2.ClassS
public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2.ProperFixed
public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2.LeavesV

public section

namespace CFSG.OddStandard.SmallF3.HypA2

open Subgroup CFSG.Blueprint CFSG.ComponentClassification CFSG.Open

@[expose] def ClosureFieldExp : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (σ : MulAut S) (P : Subgroup S), ProperFixedComp σ P →
    ∀ (τ : StatedLieTag) (n c : ℕ), LieModel S τ n 3 c →
    ∀ (τ' : StatedLieTag) (n' d : ℕ), LieModel (P ⧸ center P) τ' n' 3 d →
      c = 2 * d ∨ d = c ∨ d = 2 * c ∨ d = 4 * c ∨ d = 3 * c

@[expose] def ClosureSmallCases : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    (LieModel S .PSL 3 2 2 ∨ NativeSporadic.IsSporadic S .He ∨ NativeSporadic.IsSporadic S .M12 ∨
      NativeSporadic.IsSporadic S .J2) →
    ∀ (σ : MulAut S) (P : Subgroup S), ProperFixedComp σ P →
      Nat.card (P ⧸ center P) < 20160 ∨ LieModel (P ⧸ center P) .PSL 3 2 2

@[expose] def OmegaEightMinIndexWeak : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (H : Subgroup S), H ≠ ⊤ →
    (LieModel S .POmegaPlus 4 3 1 → 36 ≤ H.index) ∧
      (LieModel S .POmegaMinus 4 3 1 → 72 ≤ H.index)

@[expose] def ChevThreeInter : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (r : ℕ), r.Prime → r ≠ 2 → r ≠ 3 →
    HarrisLit.IsSimpleChevalleyOver 3 S → HarrisLit.IsSimpleChevalleyOver r S →
      Nat.card S ≤ 25920

structure ClosureLeaves : Prop where
  cl1 : CatLeaf.GLS3OddLieAutComponentsInput
  cl2 : ClosureFieldExp
  cl3 : ClosureSmallCases
  cl4 : OmegaEightMinIndexWeak
  cl5 : ChevThreeInter

@[expose] def ResidualTwoRank : Prop :=
  ∀ (K : Type) [Group K] [Finite K], IsQuasisimple K → IsPGroup 2 ↥(center K) →
    IsResidualA2 K → 2 ≤ CFSG.pRank 2 K ∧ (center K ≠ ⊥ → 3 ≤ CFSG.pRank 2 K)

@[expose] def ResidualNotChevOdd : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (r : ℕ), r.Prime → r ≠ 2 →
    HarrisLit.IsSimpleChevalleyOver r S →
      ¬ ((∃ n : ℕ, 8 ≤ n ∧ Nonempty (S ≃* alternatingGroup (Fin n))) ∨
        NativeSporadic.IsSporadic S .HS ∨ LieModel S .PSp 2 2 2 ∨ LieModel S .PSL 5 2 1 ∨
        LieModel S .PSU 5 2 1 ∨ LieModel S .G2 0 2 2 ∨ LieModel S .PSL 4 2 2)

@[expose] def TwoAnSL25 : Prop :=
  ∀ (Y : Type) [Group Y] [Finite Y] (n : ℕ), 7 ≤ n → GH74.GLS.IsDoubleCoverOfAlt Y n →
    ∃ N : Subgroup Y, center Y ≤ N ∧ HarrisLit.IsSLTwoOver 5 ↥N

@[expose] def Chev3DatumEnd : Prop :=
  ∀ (K : Type) [Group K] [Finite K], IsQuasisimple K → IsPGroup 2 ↥(center K) →
    InSB (K ⧸ center K) → (¬ ∃ e : ℕ, LieModel (K ⧸ center K) .PSL 2 3 e) → KDatum K

structure Leaves2 : Prop where
  closure : ClosureLeaves
  residualRank : ResidualTwoRank
  residualNotChevOdd : ResidualNotChevOdd
  twoAnSL25 : TwoAnSL25
  chev3End : Chev3DatumEnd

end CFSG.OddStandard.SmallF3.HypA2

end

namespace CFSG.OddStandard.SmallF3.HypA2Leaves
open CFSG
open Subgroup
open CFSG.ComponentClassification
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem cl24_orderOf_two {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {σ : MulAut S}
    {P : Subgroup S} (hP : HypA2.ProperFixedComp σ P) : orderOf σ = 2 := by
  have hpow : σ ^ 2 = 1 := by
    ext x
    simpa [pow_two] using hP.1 x
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    have hFtop : fixedSubgroup (1 : MulAut S) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rfl
    have : IsSimpleGroup (fixedSubgroup (1 : MulAut S)) :=
      ((MulEquiv.subgroupCongr hFtop).trans Subgroup.topEquiv).isSimpleGroup
    have hcomp : IsComponent (P.subgroupOf (fixedSubgroup (1 : MulAut S))) := hP.2.2.2
    have htop : P.subgroupOf (fixedSubgroup (1 : MulAut S)) = ⊤ := by
      rcases Subgroup.IsSubnormal.eq_bot_or_top_of_isSimpleGroup inferInstance hcomp.2 with h' | h'
      · exfalso
        have hnt : Nontrivial (P.subgroupOf (fixedSubgroup (1 : MulAut S))) :=
          CFSG.LocalCores.isQuasisimple_nontrivial hcomp.1
        rw [h'] at hnt
        exact not_nontrivial_iff_subsingleton.mpr inferInstance hnt
      · exact h'
    apply hP.2.2.1
    rw [eq_top_iff]
    intro x _
    have hmem : (⟨x, hFtop ▸ mem_top x⟩ : fixedSubgroup (1 : MulAut S)) ∈
        P.subgroupOf (fixedSubgroup (1 : MulAut S)) := htop ▸ mem_top _
    exact hmem
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime hpow hσ1

end CFSG.OddStandard.SmallF3.HypA2Leaves
