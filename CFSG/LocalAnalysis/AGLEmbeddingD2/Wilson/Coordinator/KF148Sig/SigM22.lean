module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig.SigA7
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.MaximalityAmbient.KF148Sig.M22
public import CFSG.Quasithin.H13.NQCatT3Perm
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig

open Subgroup CFSG.RankThree.LocalRank CFSG.Blueprint

theorem aschbacherSolvableCore_eq_bot_of_alt7 {S : Type*} [Group S] [Finite S]
    (e : S ≃* alternatingGroup (Fin 7)) : aschbacherSolvableCore 3 S = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup S := e.isSimpleGroup
  obtain ⟨a, b, hab⟩ := alt7_nonab
  refine aschbacherSolvableCore_eq_bot_of_isSimpleGroup ⟨e.symm a, e.symm b, fun h => hab ?_⟩
  have := congrArg e h
  simpa using this

theorem kf148SigM22 :
    CFSG.RankThree.PartTwo.Sec14.KF148SigM22 := by
  intro Γ _ _ A L K e h hker ⟨ψ⟩
  have : IsSimpleGroup NativeSporadic.M22 := CFSG.Sporadic.Mathieu.fam_m22_simplicity.2.2
  have hna : ∃ a b : NativeSporadic.M22, a * b ≠ b * a :=
    ⟨_, _, Monster.B.TwoA.Fischer.m22a_mul_m22b_ne⟩
  obtain ⟨K', hK', ⟨φ⟩⟩ := exists_of_inspect Quasithin.H13.J4.center_M22
    (CFSG.Quasithin.H13.NQCat.T3.oddInner_of_card_le Quasithin.H13.J4.center_M22
      CFSG.Sporadic.Schreier.m22_mulAut_card)
    MaximalityAmbient.KF148Sig.inspectSig148_M22
    (fun K' hK' => by
      rcases hK' with rfl | ⟨⟨e'⟩⟩
      · exact aschbacherSolvableCore_top_eq_bot hna
      · exact aschbacherSolvableCore_eq_bot_of_alt7 e')
    h hker ψ
  rcases hK' with rfl | ⟨⟨e'⟩⟩
  · exact Or.inl ⟨φ.trans Subgroup.topEquiv⟩
  · exact Or.inr ⟨φ.trans e'⟩

end CFSG.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig
