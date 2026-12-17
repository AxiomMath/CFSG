module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

namespace CFSG
end CFSG
open CFSG

/-!
# A small center lemma for `PSL₂`

The projective action of `PSL₂(K)` on the projective line is faithful and
2-transitive.  A central element therefore fixes every projective point: if it
did not fix one point, 2-transitivity would move a pair consisting of that
point and its image to a pair beginning with the image, contradicting
centrality.  This gives a compile-fast, characteristic-free proof that the
center of `PSL₂(K)` is trivial for every finite field `K`.
-/

noncomputable section

namespace CFSG.GorensteinWalter

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

private theorem psl2_two_pretransitive (K : Type*) [Field K] [Finite K] :
    MulAction.IsMultiplyPretransitive (PSL2 K)
      (ℙ K (Fin 2 → K)) 2 := by
  let q : Matrix.SpecialLinearGroup (Fin 2) K →* PSL2 K :=
    QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
  let f : (ℙ K (Fin 2 → K)) →ₑ[q] (ℙ K (Fin 2 → K)) := {
    toFun := id
    map_smul' := by
      intro g x
      change (q g) • x = g • x
      change g • x = g • x
      rfl }
  let : MulAction.IsPretransitive
      (Matrix.SpecialLinearGroup (Fin 2) K)
      (Fin 2 ↪ ℙ K (Fin 2 → K)) := inferInstance
  exact @MulAction.IsPretransitive.of_embedding _ _ _ _ _ _ _ _ q f (Fin 2)
    Function.surjective_id inferInstance

/-- The center of `PSL₂(K)` is trivial for every finite field `K`. -/
public theorem psl2_center_eq_bot (K : Type*) [Field K] [Finite K] :
    Subgroup.center (PSL2 K) = ⊥ := by
  let : MulAction (PSL2 K) (ℙ K (Fin 2 → K)) := inferInstance
  let : FaithfulSMul (PSL2 K) (ℙ K (Fin 2 → K)) := inferInstance
  have hcard : 3 ≤ Nat.card (ℙ K (Fin 2 → K)) := by
    have hfinrank : Module.finrank K (Fin 2 → K) = 2 := by simp
    rw [Projectivization.card_of_finrank_two K (Fin 2 → K) hfinrank]
    have hK : 2 ≤ Nat.card K := by
      have h := (Finite.one_lt_card : 1 < Nat.card K)
      omega
    omega
  exact center_eq_bot_of_two_pretransitive (psl2_two_pretransitive K) hcard

end CFSG.GorensteinWalter

end

namespace CFSG.RankThree.PartTwo.Sec4.Item462AltProof
open CFSG
open CFSG.GorensteinWalter

public theorem _root_.CFSG.RankThree.PartTwo.Sec14.Ronan148T.conj_injective_of_psl2 {X : Type} [Group X] {K : Type} [Field K] [Finite K]
    (e : X ≃* PSL2 K) : Function.Injective (MulAut.conj : X →* MulAut X) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hxc : x ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h := congrArg (fun φ : MulAut X => φ g) hx
    simp only [MulAut.conj_apply, MulAut.one_apply] at h
    have h' : x * g * x⁻¹ = g := h
    rw [mul_inv_eq_iff_eq_mul] at h'
    exact h'.symm
  rw [center_eq_bot_of_mulEquiv e (psl2_center_eq_bot K), Subgroup.mem_bot] at hxc
  exact hxc

end CFSG.RankThree.PartTwo.Sec4.Item462AltProof
