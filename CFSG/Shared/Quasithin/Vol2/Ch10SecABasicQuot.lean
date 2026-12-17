module

public import CFSG.Quasithin.Background.F1Models
import CFSG.Quasithin.Vol2.Ch10SecABasicQuot

namespace CFSG.Quasithin.H13.Ch8310
open CFSG.Open
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCoreOf_of_forall_commutator_mem {K : Subgroup G}
    (hc : Subgroup.center (↥K ⧸ CFSG.pCore 2 ↥K) = ⊥) {k : G} (hk : k ∈ K)
    (h : ∀ a ∈ K, k * a * k⁻¹ * a⁻¹ ∈ pCoreOf 2 K) : k ∈ pCoreOf 2 K := by
  have hz : ((⟨k, hk⟩ : ↥K) : ↥K ⧸ CFSG.pCore 2 ↥K) ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    have hcomm : ((⁅(⟨k, hk⟩ : ↥K), a⁆ : ↥K) : ↥K ⧸ CFSG.pCore 2 ↥K) = 1 := by
      refine (Vol2.Ch10.SecA.mk_eq_one_iff _).mpr ?_
      simpa [commutatorElement_def] using h a a.2
    rw [← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm] at hcomm
    exact hcomm.symm
  rw [hc, Subgroup.mem_bot] at hz
  exact (Vol2.Ch10.SecA.mk_eq_one_iff _).mp hz

end CFSG.Quasithin.H13.Ch8310
