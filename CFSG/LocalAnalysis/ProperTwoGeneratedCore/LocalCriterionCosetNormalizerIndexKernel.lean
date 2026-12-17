module

public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionPairSwapCentral
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Interfaces
import CFSG.Mathlib.GroupTheory.PGroup

public noncomputable section

namespace CFSG.ProperTwoGeneratedCore.LocalCriterionCosetNormalizerIndex

open CFSG.BenderSuzuki
open CFSG.BenderSuzuki.PFchapter1section1
open CFSG.ProperTwoGeneratedCore.LocalCriterionPairSwap

universe u v w

variable {L : Type u} {F : Type v} [Group L] [Group F]

theorem regularOn_compHom_of_odd_kernel {Omega : Type w} [MulAction F Omega]
    (f : L →* F) (hodd : Odd (Nat.card f.ker)) (A : Subgroup L)
    (hA : IsPGroup 2 A) (X : Set Omega) (hreg : IsRegularOn (A.map f) X) :
    letI : MulAction L Omega := MulAction.compHom Omega f
    IsRegularOn A X := by
  let : MulAction L Omega := MulAction.compHom Omega f
  have hinj := odd_kernel_two_subgroup_injective f hodd A hA
  intro a b ha hb
  obtain ⟨r0, hr0, huniq⟩ := hreg ha hb
  obtain ⟨r, hrA, hfr⟩ := r0.property
  let rA : A := ⟨r, hrA⟩
  refine ⟨rA, ?_, ?_⟩
  · change f r • a = b
    rw [hfr]
    exact hr0
  · intro s hs
    let s0 : A.map f := ⟨f (s : L), Subgroup.mem_map_of_mem f s.property⟩
    have hs0 : (s0 : F) • a = b := hs
    have heq : s0 = r0 := huniq s0 hs0
    apply hinj
    change f (s : L) = f r
    exact (congrArg Subtype.val heq).trans hfr.symm

end CFSG.ProperTwoGeneratedCore.LocalCriterionCosetNormalizerIndex
