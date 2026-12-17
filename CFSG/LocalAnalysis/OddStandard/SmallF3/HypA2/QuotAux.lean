module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitFixedSimple
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitFamily
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Shared.LocalAnalysis.ComponentClassification.GrSLitFixedSimple

public section

namespace CFSG.OddStandard.SmallF3.HypA2

open Subgroup CFSG.Blueprint CFSG.ComponentClassification

theorem central_quotient_two_quasisimple {A B : Type} [Group A] [Group B] [Finite A] (f : A →* B)
    (hf : Function.Surjective f) (hker : f.ker ≤ center A) (hA : HarrisLit.IsTwoQuasisimple A) :
    HarrisLit.IsTwoQuasisimple B ∧
      Nonempty (A ⧸ Open.fusionZStar A ≃* B ⧸ Open.fusionZStar B) := by
  have : Finite B := Finite.of_surjective f hf
  have : Group.IsPerfect A := hA.1
  have : Nontrivial ((A ⧸ pPrimeCore 2 A) ⧸ center (A ⧸ pPrimeCore 2 A)) :=
    hA.2.2.1.toNontrivial
  have : Nontrivial (A ⧸ pPrimeCore 2 A) :=
    (QuotientGroup.mk'_surjective (center (A ⧸ pPrimeCore 2 A))).nontrivial
  have : Nontrivial A := (QuotientGroup.mk'_surjective (pPrimeCore 2 A)).nontrivial
  have hperfB : Group.IsPerfect B := Group.IsPerfect.ofSurjective hf
  have hBnt : Nontrivial B := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have hker_top : f.ker = ⊤ := by
      rw [eq_top_iff]
      intro a _
      rw [MonoidHom.mem_ker]
      exact Subsingleton.elim (f a) 1
    have hAleZ : (⊤ : Subgroup A) ≤ center A := by rw [← hker_top]; exact hker
    have : IsMulCommutative A :=
      IsMulCommutative.of_comm fun a b =>
        (Subgroup.mem_center_iff.mp (hAleZ (show a ∈ (⊤ : Subgroup A) from trivial)) b).symm
    have hsubA : Subsingleton A := Group.IsPerfect.subsingleton_of_isMulCommutative (G := A)
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance : ¬ Subsingleton A) hsubA
  have hY : pPrimeCore 2 B ≠ ⊤ := by
    intro htop
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Nontrivial B := hBnt
    have : Group.IsPerfect B := hperfB
    have hodd : Odd (Nat.card B) := by
      have h1 := Nat.coprime_two_left.mp (CFSG.pPrimeCore_coprime_card (p := 2) (G := B))
      rwa [htop, Subgroup.card_top] at h1
    have hsolv : Group.IsSolvable B := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
    exact Group.IsPerfect.not_isSolvable (G := B) hsolv
  exact HarrisLit.Q81.isTwoQuasisimple_of_surjective hA f hf hY

theorem isTwoQuasisimple_of_isQuasisimple {K : Type} [Group K] [Finite K] (hK : IsQuasisimple K)
    (hZ : IsPGroup 2 ↥(center K)) : HarrisLit.IsTwoQuasisimple K := by
  have hO : pPrimeCore 2 K = ⊥ := GH74.GLS.C3.Layer1.P720c2.quasisimple_pPrimeCore_eq_bot hK hZ
  refine ⟨hK.1, ?_⟩
  exact CFSG.IsQuasisimple.of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hO).trans QuotientGroup.quotientBot) hK

end CFSG.OddStandard.SmallF3.HypA2
