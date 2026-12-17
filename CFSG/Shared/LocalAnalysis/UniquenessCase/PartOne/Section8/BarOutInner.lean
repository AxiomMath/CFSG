module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.BarOutInner
import CFSG.Quasithin.Background.F1Models

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_openPCoreOf_commutator_of_barAction_eq_one {K : Subgroup G} {d k : G}
    (hdN : d ∈ Subgroup.normalizer (K : Set G)) (hk : k ∈ K)
    (hd : barAction K ⟨d, hdN⟩ = 1) :
    d * k * d⁻¹ * k⁻¹ ∈ CFSG.Open.pCoreOf 2 K := by
  have hconj : d * k * d⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hdN k).mp hk
  have hmem : d * k * d⁻¹ * k⁻¹ ∈ K := K.mul_mem hconj (K.inv_mem hk)
  have h1 : (QuotientGroup.mk ⟨d * k * d⁻¹, hconj⟩ : Bar2 K) =
      QuotientGroup.mk ⟨k, hk⟩ := by
    have h := barAction_mk K ⟨d, hdN⟩ ⟨k, hk⟩
    rw [hd] at h
    have h' : ((K.normalizerMonoidHom ⟨d, hdN⟩) ⟨k, hk⟩) = ⟨d * k * d⁻¹, hconj⟩ :=
      Subtype.ext rfl
    rw [h'] at h
    simpa using h.symm
  have h2 : (QuotientGroup.mk (⟨d * k * d⁻¹ * k⁻¹, hmem⟩ : ↥K) : Bar2 K) = 1 := by
    have h3 : (⟨d * k * d⁻¹ * k⁻¹, hmem⟩ : ↥K) =
        ⟨d * k * d⁻¹, hconj⟩ * ⟨k, hk⟩⁻¹ := Subtype.ext (by simp [mul_assoc])
    rw [h3, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1]
    simp
  have hmemCore : (⟨d * k * d⁻¹ * k⁻¹, hmem⟩ : ↥K) ∈ CFSG.pCore 2 ↥K :=
    (QuotientGroup.eq_one_iff (N := CFSG.pCore 2 ↥K) _).mp h2
  exact (RankThree.PartTwo.Sec17.PropU.pu_mem_pCoreOf_iff (p := 2) (H := K)
    ⟨d * k * d⁻¹ * k⁻¹, hmem⟩).mpr hmemCore

end CFSG.LocalAnalysis.UniquenessCase.UC22
