module

public import CFSG.ClassicalInvolution.WeakCT.Sides
import CFSG.ClassicalInvolution.WeakCT.Standard

namespace CFSG.ClassicalInvolution.Phan.PhanE
open scoped MatrixGroups
variable {Fld : Type} [Field Fld]

public theorem sl3_hom_ext {G : Type*} [Group G] {φ ψ : SL(3, Fld) →* G}
    (h0 : φ.comp (WeakCT.blk Fld 0) = ψ.comp (WeakCT.blk Fld 0))
    (h1 : φ.comp (WeakCT.blk Fld 1) = ψ.comp (WeakCT.blk Fld 1)) : φ = ψ := by
  have h0' : ∀ A, φ (WeakCT.blk Fld 0 A) = ψ (WeakCT.blk Fld 0 A) :=
    fun A => DFunLike.congr_fun h0 A
  have h1' : ∀ A, φ (WeakCT.blk Fld 1 A) = ψ (WeakCT.blk Fld 1 A) :=
    fun A => DFunLike.congr_fun h1 A
  have htop : MonoidHom.eqLocus φ ψ = ⊤ := by
    rw [eq_top_iff, ← WeakCT.B12_sup_B23 (K := Fld)]
    refine sup_le ?_ ?_
    · rintro x ⟨A, rfl⟩
      exact h0' A
    · rintro x ⟨A, rfl⟩
      exact h1' A
  refine MonoidHom.ext fun x => ?_
  have hx : x ∈ MonoidHom.eqLocus φ ψ := by
    rw [htop]
    exact Subgroup.mem_top x
  exact hx

end CFSG.ClassicalInvolution.Phan.PhanE
