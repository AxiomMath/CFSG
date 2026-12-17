module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6FrobDefs
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6FrobAdd
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Group.Defs
import CFSG.Mathlib.RingTheory.ZMod.Torsion

public section

namespace CFSG.StandardType.TablePThreeKG

open CFSG CFSG.Blueprint.Chevalley CFSG.LieType.AlgebraicGroups CFSG.HardMathSupport.Timmesfeld.LangTorus
  CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

section

end

theorem frobRootMap_e6_admissible
    {L : Type} [Field L] [IsAlgClosed L]
    (S : LangSetup Tag.E6 L 3) {a : Fin Tag.E6.rank → Lˣ}
    (hT : rootDiagUnit Tag.E6 a ∈ S.D.torus) (ω : L) (hω : IsPrimitiveRoot ω 3)
    (v : Fin Tag.E6.rank → ZMod 3) (hv : ∀ i, ((a i : Lˣ) : L) = ω ^ (v i).val) :
    E6Admissible (fun i => S.ρ (Pi.single i 1)) v ((S.D.q : ℕ) : ZMod 3) ∧
      kernelRoots (rootCharHom a) =
        {γ | IsRoot Tag.E6 γ ∧ ∑ k, ((γ k : ℤ) : ZMod 3) * v k = 0} := by
  classical
  set ω₀ : Lˣ := Units.mk0 ω (hω.ne_zero (by norm_num)) with hω₀def
  have hω₀ : IsPrimitiveRoot ω₀ 3 := by
    rw [hω₀def]
    exact IsPrimitiveRoot.coe_units_iff.1 (by simpa only [Units.val_mk0] using hω)
  have hae : ∀ i, a i = ω₀ ^ (v i).val := by
    intro i
    rw [hω₀def]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hv i)
  have hrootChar : ∀ γ : Fin Tag.E6.rank → ℤ,
      rootChar a γ = ω₀ ^ (∑ k, ((v k).val : ℤ) * γ k) :=
    fun γ => e6_rootChar_eq_pow_sum a ω₀ (fun k => (v k).val) hae γ
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      exact (S.frob.isRoot_iff (Pi.single i 1)).2 (IsRoot.basis i)
    · intro i j
      exact S.frob.iform_eq (Pi.single i 1) (Pi.single j 1)
    · intro i
      have hroot := S.frob.rootChar_eq a hT (Pi.single i 1) (IsRoot.basis i)
      have hB : rootChar a (Pi.single i 1) ^ S.D.q =
          ω₀ ^ (((v i).val : ℤ) * (S.D.q : ℤ)) := by
        rw [RankThree.PartOne.KE.CTTorus.rootChar_single a i, hae i, e6TwoLangComp_natPow_eq_zpow_mul]
      have hAB : ω₀ ^ (∑ k, ((v k).val : ℤ) * (S.ρ (Pi.single i 1)) k) =
          ω₀ ^ (((v i).val : ℤ) * (S.D.q : ℤ)) := by
        rw [← hrootChar (S.ρ (Pi.single i 1)), hroot, hB]
      have hz := e6TwoLangComp_zmod_eq_of_zpow_eq hω₀ hAB
      rw [e6TwoLangComp_zmod_sum_val v (S.ρ (Pi.single i 1)), e6TwoLangComp_zmod_mul_val v S.D.q i] at hz
      exact hz
  · ext γ
    rw [kernelRoots_rootCharHom]
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    rw [hrootChar γ, hω₀.zpow_eq_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← e6TwoLangComp_zmod_sum_val v γ]

end CFSG.StandardType.TablePThreeKG

end
