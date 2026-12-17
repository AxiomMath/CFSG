module

public import CFSG.Open.StatedDefs
public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15RankTwoBorelTorus
import CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusInverters
import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherSylow
public import CFSG.Assembly.QuasithinDefs
import CFSG.CharacterTheory.Semidihedral.DihedralQuaternion
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
import CFSG.Shared.LocalAnalysis.ComponentInitial.SymplecticFlagOrder

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial

theorem hasBorelTorus_statedSp_two {F : Type} [Field F] [Finite F] [CharP F 2] {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ Nat.card F - 1)
    {U : Subgroup ↥(CFSG.Open.StatedSp 2 F)} (hU : CFSG.QuasithinUnique.IsSylowTwoOf U ⊤) :
    HasBorelTorus ↥(CFSG.Open.StatedSp 2 F) q U := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hcardq : q ∣ Nat.card Fˣ := by
    rwa [Nat.card_units]
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' q hcardq
  let P : Subgroup (Fin 2 → Fˣ) :=
    Subgroup.pi Set.univ fun i : Fin 2 =>
      (if i ∈ (Finset.univ : Finset (Fin 2)) then Subgroup.zpowers ζ else ⊥)
  let E : Subgroup (StatedSp 2 F) := P.map (SymplecticTorusWeyl.torusHom (r := 2) (k := F))
  have hET : E ≤ SymplecticTorusWeyl.torus 2 F := by
    rintro _ ⟨t, -, rfl⟩
    exact SymplecticTorusWeyl.torusHom_mem_torus t
  have hPcomm : IsMulCommutative P := by
    refine IsMulCommutative.of_comm fun a b => Subtype.ext ?_
    funext i
    exact mul_comm (a.1 i) (b.1 i)
  have hEcomm : IsMulCommutative E :=
    Subgroup.map_isMulCommutative P (SymplecticTorusWeyl.torusHom (r := 2) (k := F))
  have hcardP : Nat.card P = q ^ 2 := by
    have h := SymplecticTorusWeyl.card_pi_ite_zpowers (m := 2) (ζ := ζ) (s := Finset.univ)
    simpa [P, hζ] using h
  have hEcard : Nat.card E = q ^ 2 := by
    rw [Subgroup.card_map_of_injective
      (SymplecticTorusWeyl.torusHom_injective (r := 2) (k := F)), hcardP]
  refine HasBorelTorus.of_isSylowTwoOf (unipotent_isSylowTwoOf_top (K := F)) hU ?_
  refine ⟨E, isBorelTorus_of_le_torus (H := SymplecticTorusWeyl.torus 2 F)
    (U := SymplecticFlag.unipotent 2 F) ?_ ?_ ?_ hET ⟨hEcomm, ?_⟩ hEcard⟩
  · exact fun a ha b hb => torus_mul_comm ha hb
  · rw [SymplecticHigher.normalizer_unipotent]
    exact SymplecticFlag.torus_le_borelSubgroup
  · intro g hg
    rw [SymplecticHigher.normalizer_unipotent] at hg
    exact exists_unipotent_mul_torus hg
  · intro x hx
    exact SymplecticTorusWeyl.pow_eq_one_of_mem_map_pi_ite_zpowers (m := 2) hζ hx

end CFSG.LocalAnalysis.RankThreeUC.S15

end
