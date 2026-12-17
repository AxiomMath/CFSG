module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Defs
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Struct
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5B513Norm

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {z : G} {r : G} {B : Subgroup G} {A : Subgroup G} {K₁ : Subgroup G} {K₂ : Subgroup G} {h : G}

public theorem Sec5HCtx.mem_normalizer_of_cent (h36 : Asc82Lemma36)
    (c : Sec5HCtx G t L S z r B A K₁ K₂ h) {g : G} (hgt : g ∈ centralizer ({t} : Set G))
    (hgz : g ∈ centralizer ({z} : Set G)) :
    g ∈ normalizer ((K₁ ⊔ K₂ : Subgroup G) : Set G) := by
  have hL : g ∈ normalizer (L : Set G) := sec4_mem_normalizer h36 c.toSec3SettingLB g hgt
  have hC : g ∈ normalizer ((centralizer ({z} : Set G) : Subgroup G) : Set G) :=
    Subgroup.le_normalizer hgz
  have hinf : g ∈ normalizer ((L ⊓ centralizer ({z} : Set G) : Subgroup G) : Set G) :=
    LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf hL hC
  have htwo : g ∈ normalizer ((twoRes (L ⊓ centralizer ({z} : Set G)) : Subgroup G) : Set G) :=
    sec5b513_mem_normalizer_twoRes hinf
  rwa [← c.prod] at htwo

end CFSG.OddStandard.SmallF3.Omega
