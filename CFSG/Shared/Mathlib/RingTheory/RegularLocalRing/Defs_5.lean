module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CFSG.Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.LocalAnalysis.WeakClosure81.PSpOuter
open Matrix
variable {F : Type} [Field F] {r : ℕ}

public lemma exists_eigenspace_finrank_ge {A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    (h2 : (2 : F) ≠ 0) (hAA : A * A = 1) :
    ∃ U : Submodule F (Fin r ⊕ Fin r → F),
      (U = LinearMap.ker (Matrix.toLin' (A - 1)) ∨
        U = LinearMap.ker (Matrix.toLin' (A + 1))) ∧ r ≤ Module.finrank F U := by
  set Vp : Submodule F (Fin r ⊕ Fin r → F) := LinearMap.ker (Matrix.toLin' (A - 1)) with hVp
  set Vm : Submodule F (Fin r ⊕ Fin r → F) := LinearMap.ker (Matrix.toLin' (A + 1)) with hVm
  have hsup : Vp ⊔ Vm = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hAx : A *ᵥ (A *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    have hx : x = (2 : F)⁻¹ • (x + A *ᵥ x) + (2 : F)⁻¹ • (x - A *ᵥ x) := by
      rw [← smul_add, show x + A *ᵥ x + (x - A *ᵥ x) = (2 : F) • x by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [hVp, mem_ker_sub_one_iff, Matrix.mulVec_smul, Matrix.mulVec_add, hAx, add_comm]
    · rw [hVm, mem_ker_add_one_iff, Matrix.mulVec_smul, Matrix.mulVec_sub, hAx,
        ← neg_sub x (A *ᵥ x), smul_neg]
  have hle : Module.finrank F ↥(Vp ⊔ Vm) ≤ Module.finrank F ↥Vp + Module.finrank F ↥Vm :=
    Submodule.finrank_add_le_finrank_add_finrank Vp Vm
  rw [hsup, finrank_top F (Fin r ⊕ Fin r → F), Module.finrank_fintype_fun_eq_card F,
    Fintype.card_sum, Fintype.card_fin] at hle
  have hcase : r ≤ Module.finrank F ↥Vp ∨ r ≤ Module.finrank F ↥Vm := by omega
  rcases hcase with h | h
  · exact ⟨Vp, Or.inl hVp, h⟩
  · exact ⟨Vm, Or.inr hVm, h⟩

end CFSG.LocalAnalysis.WeakClosure81.PSpOuter
