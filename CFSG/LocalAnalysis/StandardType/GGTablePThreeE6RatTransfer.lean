module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TableTDefs
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.StandardType.TablePThreeKG

open CFSG CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.AlgebraicGroups CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

section

end

theorem e6_kerComponent_of_component {L : Type} [Field L] {ω : L} (hω : IsPrimitiveRoot ω 3)
    {a : Fin Tag.E6.rank → Lˣ} (v : Fin Tag.E6.rank → ZMod 3)
    (hv : ∀ i, ((a i : Lˣ) : L) = ω ^ (v i).val) (i : KernelComponent (rootCharHom a)) :
    E6KerComponent v (componentRoots (rootCharHom a) i) := by
  classical
  set ω₀ : Lˣ := Units.mk0 ω (hω.ne_zero (by norm_num)) with hω₀def
  have hω₀ : IsPrimitiveRoot ω₀ 3 := by
    rw [hω₀def]
    exact IsPrimitiveRoot.coe_units_iff.1 (by simpa only [Units.val_mk0] using hω)
  have hae : ∀ i, a i = ω₀ ^ (v i).val := by
    intro i
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hv i
  have hrootChar : ∀ γ : Fin Tag.E6.rank → ℤ,
      rootChar a γ = ω₀ ^ (∑ k, ((v k).val : ℤ) * γ k) :=
    fun γ => e6_rootChar_eq_pow_sum a ω₀ (fun k => (v k).val) hae γ
  have hkernel : kernelRoots (rootCharHom a) = kernelRoots (e6Chi v) := by
    ext γ
    rw [kernelRoots_rootCharHom]
    show (IsRoot Tag.E6 γ ∧ rootChar a γ = 1) ↔
      (IsRoot Tag.E6 γ ∧ e6Chi v (Multiplicative.ofAdd γ) = 1)
    refine and_congr_right fun _ => ?_
    have hchi : e6Chi v (Multiplicative.ofAdd γ) =
        Multiplicative.ofAdd (∑ k, ((γ k : ℤ) : ZMod 3) * v k) := rfl
    rw [hchi]
    calc rootChar a γ = 1
        ↔ ω₀ ^ (∑ k, ((v k).val : ℤ) * γ k) = 1 := by rw [hrootChar γ]
      _ ↔ (3 : ℤ) ∣ ∑ k, ((v k).val : ℤ) * γ k := hω₀.zpow_eq_one_iff_dvd _
      _ ↔ (((∑ k, ((v k).val : ℤ) * γ k) : ℤ) : ZMod 3) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
      _ ↔ ∑ k, ((γ k : ℤ) : ZMod 3) * v k = 0 := by rw [e6TwoLangComp_zmod_sum_val]
      _ ↔ Multiplicative.ofAdd (∑ k, ((γ k : ℤ) : ZMod 3) * v k) = 1 :=
            (ofAdd_eq_one).symm
  obtain ⟨α, rfl⟩ := Quotient.exists_rep i
  have hα' : (α : Fin Tag.E6.rank → ℤ) ∈ kernelRoots (e6Chi v) := by
    rw [← hkernel]
    exact α.2
  exact ⟨⟦⟨α.1, hα'⟩⟧, OddToralOrdinary.componentRoots_eq_of_kernelRoots_eq hkernel α.2 hα'⟩

end CFSG.StandardType.TablePThreeKG

end
