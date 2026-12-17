module

public import CFSG.Quasithin.Background.C2Defs
import CFSG.Mathlib.GroupTheory.QuotientGroup.Defs
import CFSG.Quasithin.Background.B6Sections

namespace CFSG.Quasithin.SmithC27
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_oTwoZIn_iff {K : Subgroup G} {x : G} :
    x ∈ oTwoZIn K ↔ x ∈ K ∧ ∀ w ∈ K, x * w * x⁻¹ * w⁻¹ ∈ pCoreOf 2 K := by
  unfold oTwoZIn preimageModTwoCore
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun w hw => ?_⟩
    have hy' := Subgroup.mem_center_iff.mp (Subgroup.mem_comap.mp hy)
      (QuotientGroup.mk (⟨w, hw⟩ : ↥K))
    have := (mk_comm_iff (CFSG.pCore 2 ↥K) y ⟨w, hw⟩).mp hy'.symm
    exact (szN4_mem_pCore_iff _).mp this
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_comap.mpr ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    exact ((mk_comm_iff (CFSG.pCore 2 ↥K) ⟨x, hx⟩ w).mpr
      ((szN4_mem_pCore_iff _).mpr (hc w w.2))).symm

end CFSG.Quasithin.SmithC27
