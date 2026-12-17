module

public import CFSG.GH74.GLS.Classes
public import CFSG.LocalAnalysis.ComponentClassification.GSYard02QuatTensor

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02.L4U4
open CFSG
open Subgroup
open CFSG.GH74.GLS
open CFSG.Assembly.LowTwoRank
variable {K : Type} [Group K] [Finite K]

public theorem quatIn_of_sylow_sl2 {q : ℕ} (hq : Odd q) {E₁ Q₁ : Subgroup K} {z : K}
    (hsl2 : HasSL2Model ↥E₁ (fun r => r = q)) (hQE : Q₁ ≤ E₁)
    (hQcard : Nat.card ↥Q₁ = 2 ^ (Nat.card ↥E₁).factorization 2) (hzQ : z ∈ Q₁)
    (hz2 : z * z = 1) (hz1 : z ≠ 1) : QuatIn z Q₁ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, iF, fF, hF, ⟨e⟩⟩ := hsl2
  have hFodd : Odd (Nat.card F) := by rw [show Nat.card F = q from hF]; exact hq
  let e' : ↥E₁ ≃* Matrix.SpecialLinearGroup (Fin 2) F :=
    e.trans (specialLinearGroupEquivStatedSL 2 F).symm
  have hS : Nat.card ↥(Q₁.subgroupOf E₁) = 2 ^ (Nat.card ↥E₁).factorization 2 := by
    rw [← hQcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQE).toEquiv
  let S₁ : Sylow 2 ↥E₁ := Sylow.ofCard _ hS
  have hS₁ : (S₁ : Subgroup ↥E₁) = Q₁.subgroupOf E₁ := rfl
  let P₂ : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) F) :=
    S₁.mapSurjective (f := e'.toMonoidHom) e'.surjective
  obtain ⟨n, hn3, ⟨eq⟩⟩ := CFSG.Semidihedral.OddFieldSL2.sylow_two_quaternion F hFodd P₂
  have hP₂ : (P₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) =
      (Q₁.subgroupOf E₁).map e'.toMonoidHom := by
    rw [← hS₁]
    exact Sylow.coe_mapSurjective _ _
  let eQ : ↥Q₁ ≃* ↥(P₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) :=
    ((Subgroup.subgroupOfEquivOfLe hQE).symm.trans
      (Subgroup.equivMapOfInjective _ e'.toMonoidHom e'.injective)).trans
        (MulEquiv.subgroupCongr hP₂.symm)
  have hz2' : (⟨z, hzQ⟩ : ↥Q₁) * ⟨z, hzQ⟩ = 1 := Subtype.ext hz2
  have hz1' : (⟨z, hzQ⟩ : ↥Q₁) ≠ 1 := fun h => hz1 (congrArg Subtype.val h)
  have hm : ∃ h, 2 ^ (n - 2) = 2 * h :=
    ⟨2 ^ (n - 3), by rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_comm]⟩
  exact QuatIn.of_quatData hzQ
    (QuatData.of_equiv_quaternion hm (pow_pos (by norm_num) _) (eQ.trans eq) hz2' hz1')

end CFSG.ComponentClassification.Sol76.Sig.GSYard02.L4U4
