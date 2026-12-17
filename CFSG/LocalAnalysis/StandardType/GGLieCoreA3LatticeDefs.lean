module

public import CFSG.LocalAnalysis.StandardType.GGLieCoreA3DatumDefs

public section

namespace CFSG.StandardType.LieCore

open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Universal
  CFSG.StandardType CFSG.StandardType.GGFinModel CFSG.LieType.Chevalley
  CFSG.LieType.AlgebraicGroups CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.RankThree.PartOne.KE
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.Open (StatedLieTag)
open Matrix

@[expose] def a3Ker (τ : Tag) (c₁ c₂ : Fin τ.rank → ZMod 3) : Set (Fin τ.rank → ℤ) :=
  {γ | IsRoot τ γ ∧ ggLiePair γ c₁ = 0 ∧ ggLiePair γ c₂ = 0}

@[expose] def a3Comp (τ : Tag) (c₁ c₂ : Fin τ.rank → ZMod 3) (m : Fin τ.rank → ℤ) :
    Set (Fin τ.rank → ℤ) :=
  {δ | δ ∈ a3Ker τ c₁ c₂ ∧ Relation.EqvGen (fun α β : Fin τ.rank → ℤ =>
    α ∈ a3Ker τ c₁ c₂ ∧ β ∈ a3Ker τ c₁ c₂ ∧ α ⬝ᵥ (τ.symmetrizedCartan *ᵥ β) ≠ 0) m δ}

@[expose] def A3SpecF4 : Prop :=
  ∀ c₁ c₂ : Fin (langTag .F4).rank → ZMod 3, (∀ s t : ZMod 3, s • c₁ + t • c₂ = 0 → s = 0 ∧ t = 0) →
    ∀ m ∈ a3Ker (langTag .F4) c₁ c₂, (a3Comp (langTag .F4) c₁ c₂ m).ncard ≠ 12

@[expose] def A3SpecTwE6 : Prop :=
  ∀ (w : WeylGroup (langTag .twistedE6)) (c₁ c₂ : Fin (langTag .twistedE6).rank → ZMod 3),
    (∀ s t : ZMod 3, s • c₁ + t • c₂ = 0 → s = 0 ∧ t = 0) →
    (∀ γ, IsRoot (langTag .twistedE6) γ →
      ggLiePair (w • ggGraphLat .twistedE6 γ) c₁ = 2 * ggLiePair γ c₁) →
    (∀ γ, IsRoot (langTag .twistedE6) γ →
      ggLiePair (w • ggGraphLat .twistedE6 γ) c₂ = 2 * ggLiePair γ c₂) →
    ∀ m ∈ a3Ker (langTag .twistedE6) c₁ c₂,
      (a3Comp (langTag .twistedE6) c₁ c₂ m).ncard = 12 →
      (fun u => w • ggGraphLat .twistedE6 u) '' a3Comp (langTag .twistedE6) c₁ c₂ m =
        a3Comp (langTag .twistedE6) c₁ c₂ m →
      twistInner (a3Comp (langTag .twistedE6) c₁ c₂ m)
        (fun u => w • ggGraphLat .twistedE6 u) → False

end CFSG.StandardType.LieCore

end

namespace CFSG.StandardType.LieCore
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.StandardType
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Matrix

public lemma ggLieE6A_kernelRoots_eq {τ : Tag} {L : Type} [Field L]
    (a₁ a₂ : Fin τ.rank → Lˣ) (c₁ c₂ : Fin τ.rank → ZMod 3)
    (hd1 : ∀ γ, rootChar a₁ γ = 1 ↔ ggLiePair γ c₁ = 0)
    (hd2 : ∀ γ, rootChar a₂ γ = 1 ↔ ggLiePair γ c₂ = 0) :
    kernelRoots (jointChar a₁ a₂) = a3Ker τ c₁ c₂ := by
  ext γ
  simp only [kernelRoots, Set.mem_ofPred_eq, a3Ker, ggLieE6A_jointChar_ofAdd,
    Prod.mk_eq_one, hd1 γ, hd2 γ]

end CFSG.StandardType.LieCore
