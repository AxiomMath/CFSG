module

import Lean
public import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSPosDefs
public import CFSG.RankThree.Classical.OrthogonalOrderThree

public section

namespace CFSG.StandardType

open CFSG.ClassicalInvolution.Phan CFSG.LieType.Universal.Unitary
  CFSG.RankThree.Classical Matrix

open scoped MatrixGroups

noncomputable def ggNSPosPC_subgroupOfEquiv {G : Type*} [Group G] (H K : Subgroup G) :
    ↥(H.subgroupOf K) ≃ ↥(H ⊓ K) where
  toFun x := ⟨x.1.1, Subgroup.mem_inf.mpr
    ⟨Subgroup.mem_subgroupOf.mp x.2, x.1.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, Subgroup.mem_subgroupOf.mpr y.2.1⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl

theorem ggNSPosPC_pow_pi_zmod {p n : ℕ} [NeZero p] (x : Fin n → Multiplicative (ZMod p)) :
    x ^ p = 1 := by
  funext l
  rw [Pi.pow_apply, Pi.one_apply]
  have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (ZMod p) = p
    exact Nat.card_zmod p
  have h := pow_card_eq_one (x := x l)
  rwa [hcard] at h

theorem ggNSPosPC_coe_ggPermSU_swap {K : Type} [Field K] [Finite K] [CharP K 2] {f n : ℕ}
    (i j : Fin n) :
    ((ggPermSU (K := K) (f := f) (Equiv.swap i j) : Su K 2 f n) : GL (Fin n) K) =
      CFSG.RankThree.Classical.permGL (Equiv.swap i j) := by
  apply Units.ext
  ext a b
  unfold CFSG.RankThree.Classical.permGL
  rw [MonoidHom.coe_toHomUnits, Matrix.permMatrixHom_apply, Equiv.swap_inv]
  rfl

end CFSG.StandardType

end
