module

public import CFSG.Open.StatedDefs
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import CFSG.RankThree.PartOne.K159.Klein

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LieType.Universal.Spin (quadPlus coe_quadPlus)
open CFSG.RankThree.PartOne.K159
open CFSG.RankThree.PartOne.K159.Klein
open CFSG.RankThree.PartOne.KCOrthogonal
open Matrix (SpecialLinearGroup)

public theorem kleinCommutatorOrthogonalSix {K : Type} [Field K] [Finite K] [CharP K 2]
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (Q : QuadraticForm K W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hd : Module.finrank K W = 6)
    (hts : ∃ U : Submodule K W, Module.finrank K U = 3 ∧ ∀ u ∈ U, Q u = 0) :
    Nonempty (commutator (TauCeti.QuadraticMap.orthogonalGroup Q) ≃* StatedSL 4 K) := by
  obtain ⟨e⟩ := exists_isometry_quadPlus_three Q hQ hd hts
  obtain ⟨hs, hp⟩ := sl4_isSimpleGroup_and_perfect (K := K)
  have hρinj := transportHom_injective e (Klein.rho : SpecialLinearGroup (Fin 4) K →* _)
    rho_injective
  have hρmem := transportHom_mem e (Klein.rho : SpecialLinearGroup (Fin 4) K →* _) rho_mem
  set O := TauCeti.QuadraticMap.orthogonalGroup Q with hO
  set ρ := transportHom e (Klein.rho : SpecialLinearGroup (Fin 4) K →* _) with hρ
  have hle : ρ.range ≤ O := by
    rintro _ ⟨g, rfl⟩
    exact hρmem g
  have hcard : Nat.card O = 2 * Nat.card (SpecialLinearGroup (Fin 4) K) := by
    rw [CFSG.Timmesfeld.ClassicalOrders.card_orthogonalGroup_congr e,
      card_orthogonalGroup_quadPlus_three]
  obtain ⟨-, -, -, -, -, -, hcomm, -⟩ := derived_of_index_two_model O ρ hρinj hle hcard
  have h1 : (commutator ↥O).map O.subtype = ρ.range := by
    rw [Subgroup.map_subtype_commutator, hcomm]
  let e1 : commutator ↥O ≃* ρ.range :=
    (Subgroup.equivMapOfInjective _ O.subtype O.subtype_injective).trans
      (MulEquiv.subgroupCongr h1)
  let e2 : ρ.range ≃* SpecialLinearGroup (Fin 4) K := (MonoidHom.ofInjective hρinj).symm
  exact ⟨e1.trans (e2.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 4 K))⟩

end CFSG.LocalAnalysis.WeakClosure81
