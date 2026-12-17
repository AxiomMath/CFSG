module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.M12Model

namespace CFSG.OddStandard.SmallF3.HarrisU33
open Subgroup
variable {G : Type*} [Group G]

public lemma comap_centralizer_singleton (φ : M12Mod →* G) (hφ : Function.Injective φ)
    (m : M12Mod) :
    (Subgroup.centralizer ({φ m} : Set G)).comap φ =
      Subgroup.centralizer ({m} : Set M12Mod) := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    apply hφ
    rw [map_mul, map_mul]
    exact h
  · intro h
    simpa using h.map φ

end CFSG.OddStandard.SmallF3.HarrisU33

namespace CFSG.OddStandard.SmallF3.HarrisU33
open Subgroup
variable {G : Type*} [Group G]

public lemma range_inf_eq_map_comap (φ : M12Mod →* G) (K : Subgroup G) :
    φ.range ⊓ K = (K.comap φ).map φ := by
  rw [← Subgroup.map_comap_eq_self (f := φ) (H := φ.range ⊓ K) inf_le_left]
  rw [Subgroup.comap_inf, MonoidHom.comap_range_self, top_inf_eq]

end CFSG.OddStandard.SmallF3.HarrisU33
