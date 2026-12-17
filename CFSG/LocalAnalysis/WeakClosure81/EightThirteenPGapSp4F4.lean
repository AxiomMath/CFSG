module

public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapSp4Central
public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapSp4Par
public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapSp4Iso
public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapMap
public import CFSG.LocalAnalysis.WeakClosure81.EightThirteenPGapGen
import CFSG.Shared.Mathlib.Algebra.CharP.CharAndCard

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsSp4)
open CFSG.Assembly.LowTwoRank (StatedSp)
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag (unipotent)

theorem rankTwoParabData_statedSp {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4) (S : Sylow 2 (StatedSp 2 F)) :
    RankTwoParabData (S : Subgroup (StatedSp 2 F)) := by
  have : CharP F 2 := ComponentInitial.FieldFourCover.charP_two_of_card hF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨U, hU⟩ :=
    CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.exists_sylow_unipotent (K := F) 2 2
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (StatedSp 2 F) U S
  let e : StatedSp 2 F ≃* StatedSp 2 F := MulAut.conj g
  have hSmap : (S : Subgroup (StatedSp 2 F)) =
      (U : Subgroup (StatedSp 2 F)).map e.toMonoidHom := by
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; rfl
  have hUdata : RankTwoParabData (U : Subgroup (StatedSp 2 F)) := by
    rw [hU]
    exact rankTwoParabData_unipotent_sp4 (F := F) hF
  rw [hSmap]
  exact rankTwoParabData_map e hUdata

theorem centralKData_statedSp {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4) (S : Sylow 2 (StatedSp 2 F)) {A : Subgroup (StatedSp 2 F)}
    (hAS : A ≤ (S : Subgroup (StatedSp 2 F)))
    (hAc : A ≤ centralizer ((S : Subgroup (StatedSp 2 F)) : Set (StatedSp 2 F)))
    (hA4 : Nat.card ↥A = 4) (hT : TISIn (⊤ : Subgroup (StatedSp 2 F)) A) :
    CentralKData (S : Subgroup (StatedSp 2 F)) A := by
  have : CharP F 2 := ComponentInitial.FieldFourCover.charP_two_of_card hF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨U, hU⟩ :=
    CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.exists_sylow_unipotent (K := F) 2 2
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (StatedSp 2 F) U S
  let e : StatedSp 2 F ≃* StatedSp 2 F := MulAut.conj g
  let f : StatedSp 2 F ≃* StatedSp 2 F := e.symm
  have hSmap : (S : Subgroup (StatedSp 2 F)) =
      (U : Subgroup (StatedSp 2 F)).map e.toMonoidHom := by
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; rfl
  have hSf : (S : Subgroup (StatedSp 2 F)).map f.toMonoidHom =
      (U : Subgroup (StatedSp 2 F)) := by
    rw [hSmap]
    exact OddStandard.Solomon75.map_symm_map_mulEquiv e (U : Subgroup (StatedSp 2 F))
  have hAU : (A.map f.toMonoidHom) ≤ (unipotent 2 F : Subgroup (StatedSp 2 F)) := by
    rw [← hU, ← hSf]
    exact Subgroup.map_mono (f := f.toMonoidHom) hAS
  have hAcU : (A.map f.toMonoidHom) ≤
      centralizer ((unipotent 2 F : Subgroup (StatedSp 2 F)) : Set (StatedSp 2 F)) := by
    have h := Subgroup.map_mono (f := f.toMonoidHom) hAc
    rw [map_centralizer_subgroup f (S : Subgroup (StatedSp 2 F)), hSf, hU] at h
    exact h
  have hA4' : Nat.card ↥(A.map f.toMonoidHom) = 4 := by
    rw [Subgroup.card_map_of_injective (f := f.toMonoidHom) f.injective, hA4]
  have hT' : TISIn (⊤ : Subgroup (StatedSp 2 F)) (A.map f.toMonoidHom) :=
    tisIn_top_map f hT
  have hUdata : CentralKData (unipotent 2 F : Subgroup (StatedSp 2 F))
      (A.map f.toMonoidHom) :=
    centralKData_unipotent_sp4 (F := F) hF hAU hAcU hA4' hT'
  have hSe : (unipotent 2 F : Subgroup (StatedSp 2 F)).map e.toMonoidHom =
      (S : Subgroup (StatedSp 2 F)) := by
    rw [← hU, ← hSmap]
  have hAe : (A.map f.toMonoidHom).map e.toMonoidHom = A :=
    map_map_symm_self e A
  have hmap : CentralKData ((unipotent 2 F : Subgroup (StatedSp 2 F)).map e.toMonoidHom)
      ((A.map f.toMonoidHom).map e.toMonoidHom) := centralKData_map e hUdata
  rw [hSe, hAe] at hmap
  exact hmap

theorem choiceOfKTop_statedSp {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4) (rk : Prop) : ChoiceOfKTop (StatedSp 2 F) rk := by
  refine choiceOfKTop_of_central_data rk fun S hS => ?_
  obtain ⟨P, rfl⟩ := exists_sylow_eq_of_isSylowIn_top hS
  refine ⟨?_, Or.inr (rankTwoParabData_statedSp (F := F) hF P)⟩
  intro A hAS hAc _hAe hA4 hT
  exact centralKData_statedSp (F := F) hF P hAS hAc hA4 hT

theorem choiceOfKOn_shapeSp4 : ChoiceOfKOn ShapeSp4 :=
  choiceOfKOn_of_top ShapeSp4 fun Y _ _ L hL => by
    obtain ⟨F, _, _, hF, ⟨e⟩⟩ := exists_mulEquiv_statedSp_of_isSp4 hL.2
    exact ⟨StatedSp 2 F, inferInstance, e, choiceOfKTop_statedSp hF _⟩

end CFSG.LocalAnalysis.WeakClosure81

end
