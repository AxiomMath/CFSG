module

public import CFSG.LocalAnalysis.StandardType.GGLieCoreA3DatumDefs
public import CFSG.LocalAnalysis.StandardType.GGLieCoreA3LatticeDefs
public import CFSG.LocalAnalysis.StandardType.GGLieCoreA3DictTorus

public section

namespace CFSG.StandardType.LieCore

open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Universal
  CFSG.StandardType CFSG.StandardType.GGFinModel CFSG.LieType.Chevalley
  CFSG.LieType.AlgebraicGroups CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.RankThree.PartOne.KE
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.Open (StatedLieTag)
open Matrix

private lemma ggLieA3Lat_componentRoots_eq_a3Comp {τ : Tag} {L : Type} [Field L]
    (a₁ a₂ : Fin τ.rank → Lˣ) (c₁ c₂ : Fin τ.rank → ZMod 3)
    (hK : kernelRoots (jointChar a₁ a₂) = a3Ker τ c₁ c₂)
    (i : KernelComponent (jointChar a₁ a₂)) (m : Fin τ.rank → ℤ)
    (hm : m ∈ componentRoots (jointChar a₁ a₂) i) :
    componentRoots (jointChar a₁ a₂) i = a3Comp τ c₁ c₂ m := by
  obtain ⟨hmk, hmi⟩ := hm
  ext α
  constructor
  · intro hα
    obtain ⟨hαk, hαi⟩ := hα
    have hαk' : α ∈ a3Ker τ c₁ c₂ := by rwa [hK] at hαk
    refine ⟨hαk', ?_⟩
    have hsub : (kernelRootSetoid (jointChar a₁ a₂)).r ⟨α, hαk⟩ ⟨m, hmk⟩ :=
      Quotient.exact (hαi.trans hmi.symm)
    have hamb := (ggLieE6A_eqvGen_transfer (jointChar a₁ a₂) hαk hmk).1 hsub
    rw [hK] at hamb
    exact Relation.EqvGen.symm _ _ hamb
  · intro hα
    obtain ⟨hαk', hEqv⟩ := hα
    have hαk : α ∈ kernelRoots (jointChar a₁ a₂) := by rwa [← hK] at hαk'
    refine ⟨hαk, ?_⟩
    have hEqv' : Relation.EqvGen (fun (u v : Fin τ.rank → ℤ) =>
        u ∈ kernelRoots (jointChar a₁ a₂) ∧ v ∈ kernelRoots (jointChar a₁ a₂) ∧
        u ⬝ᵥ (τ.symmetrizedCartan *ᵥ v) ≠ 0) α m := by
      rw [← hK] at hEqv
      exact Relation.EqvGen.symm _ _ hEqv
    exact (Quotient.sound
      ((ggLieE6A_eqvGen_transfer (jointChar a₁ a₂) hαk hmk).2 hEqv')).trans hmi

theorem ggLieA3LatticeNo_of_spec
    (hF : A3SpecF4) (hE : A3SpecTwE6) : GGLieA3LatticeNo := by
  intro t ht w a₁ a₂ h₃₁ h₃₂ hch₁ hch₂ hcard i hnc himg hin
  obtain ⟨c₁, c₂, hd1, hd2, hd3, hd4, hd5⟩ := ggLie_torus_dictionary a₁ a₂ h₃₁ h₃₂
  have hK : kernelRoots (jointChar a₁ a₂) = a3Ker (langTag t) c₁ c₂ :=
    ggLieE6A_kernelRoots_eq a₁ a₂ c₁ c₂ hd1 hd2
  have hindep : ∀ s t : ZMod 3, s • c₁ + t • c₂ = 0 → s = 0 ∧ t = 0 :=
    hd5.mp hcard
  rcases ht with rfl | rfl
  · have hne : (componentRoots (jointChar a₁ a₂) i).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hnc]; norm_num)
    obtain ⟨m, hm⟩ := hne
    have hcomp := ggLieA3Lat_componentRoots_eq_a3Comp a₁ a₂ c₁ c₂ hK i m hm
    have hmk : m ∈ a3Ker (langTag .F4) c₁ c₂ := by
      rw [← hK]
      exact hm.1
    have hF' := hF c₁ c₂ hindep m hmk
    rw [← hcomp] at hF'
    exact hF' hnc
  · have hne : (componentRoots (jointChar a₁ a₂) i).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hnc]; norm_num)
    obtain ⟨m, hm⟩ := hne
    have hcomp := ggLieA3Lat_componentRoots_eq_a3Comp a₁ a₂ c₁ c₂ hK i m hm
    have hmk : m ∈ a3Ker (langTag .twistedE6) c₁ c₂ := by
      rw [← hK]
      exact hm.1
    have hlang₁ : ∀ γ, IsRoot (langTag .twistedE6) γ →
        ggLiePair (w • ggGraphLat .twistedE6 γ) c₁ = 2 * ggLiePair γ c₁ :=
      fun γ hγ => (hd3 γ (w • ggGraphLat .twistedE6 γ)).1 (hch₁ γ hγ)
    have hlang₂ : ∀ γ, IsRoot (langTag .twistedE6) γ →
        ggLiePair (w • ggGraphLat .twistedE6 γ) c₂ = 2 * ggLiePair γ c₂ :=
      fun γ hγ => (hd4 γ (w • ggGraphLat .twistedE6 γ)).1 (hch₂ γ hγ)
    have hnc' : (a3Comp (langTag .twistedE6) c₁ c₂ m).ncard = 12 := by
      rw [← hcomp]
      exact hnc
    have himg' : (fun u => w • ggGraphLat .twistedE6 u) ''
        a3Comp (langTag .twistedE6) c₁ c₂ m = a3Comp (langTag .twistedE6) c₁ c₂ m := by
      rw [← hcomp]
      exact himg
    have hin' : twistInner (a3Comp (langTag .twistedE6) c₁ c₂ m)
        (fun u => w • ggGraphLat .twistedE6 u) := by
      rw [← hcomp]
      exact hin
    exact hE w c₁ c₂ hindep hlang₁ hlang₂ m hmk hnc' himg' hin'

end CFSG.StandardType.LieCore
