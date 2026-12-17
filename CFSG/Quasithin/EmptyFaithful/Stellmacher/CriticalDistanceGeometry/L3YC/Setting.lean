module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.CriticalDistanceGeometry.L3YC.SylowCentralizer
public import CFSG.Quasithin.EmptyFaithful.SBd5Dec
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

open CFSG.QuasithinUnique (quasithinIsQTKECat)

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.S1417
  CFSG.Quasithin.S153D

namespace Stellmacher.CD.L3YC

variable {G : Type} [Group G] [Finite G]

theorem lFamily_of_ctx {T Mc M V₁ V₂ Yp I L : Subgroup G} {t : G}
    (c : Ctx15316 T Mc M V₁ V₂ Yp I L t) (hSL : Sgp153 T V₁ ≤ Subgroup.normalizer (L : Set G)) :
    L ∈ lFamily (Sgp153 T V₁) := by
  have hc := c.conc
  have hLc : L ∈ cComp (thompsonJ I) := by
    obtain ⟨h, -⟩ := hc
    exact h
  have hLI : L ∈ cComp I := mem_cComp_of_mem_cComp_thompsonJ hLc
  have hcomp : L ∈ cComp (L ⊔ Sgp153 T V₁) := S151TC.mem_cComp_sup_of_normalizer hLI hSL
  exact hcomp

end Stellmacher.CD.L3YC

end CFSG.Quasithin
