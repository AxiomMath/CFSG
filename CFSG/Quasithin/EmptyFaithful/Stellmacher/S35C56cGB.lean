module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.F1Basic
public import CFSG.Quasithin.Background.F7Geometry
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S34Mod2
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.F7
open CFSG.Quasithin.F53Mod

namespace F53.Stellmacher

open CosetGeom F53

namespace S35.C56

variable {G : Type} [Group G]

theorem relIndex_le_of_le [Finite G] {E I U : Subgroup G} (hIU : I ≤ U) :
    E.relIndex I ≤ E.relIndex U :=
  Subgroup.relIndex_le_of_le_right hIU (Stroth.s1_relIndex_ne_zero E U)

theorem mem_normalizer_of_sec {X E F U : Subgroup G} (hs : IsSec X E F) (hEU : E ≤ U)
    (hUF : U ≤ F) {g : G} (hg : g ∈ F) : g ∈ Subgroup.normalizer (U : Set G) := by
  have key : ∀ g ∈ F, ∀ u ∈ U, g * u * g⁻¹ ∈ U := by
    intro g hg u hu
    have h1 : g * u * g⁻¹ * u⁻¹ ∈ E := hs.comm g hg u (hUF hu)
    have := U.mul_mem (hEU h1) hu
    simpa [mul_assoc] using this
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨key g hg u, fun hu => ?_⟩
  have := key g⁻¹ (F.inv_mem hg) _ hu
  simpa [mul_assoc] using this

end S35.C56

end F53.Stellmacher

end CFSG.Quasithin
