module

public import CFSG.Quasithin.Background.A3ComponentsCore
public import CFSG.Quasithin.Background.F7Basic
import CFSG.Quasithin.Background.A3ComponentsQuotient

namespace CFSG.Quasithin.H13.L1233
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {K : Subgroup G}

omit [Finite G] in
omit [Finite G] in
public theorem conjSub_mem_cComp {H K : Subgroup G} (hK : K ∈ cComp H) {g : G} (hg : g ∈ H) :
    conjSub g K ∈ cComp H := by
  have h := cComp_map_mulEquiv (MulAut.conj g) hK
  have hH : H.map (MulAut.conj g).toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact H.mul_mem (H.mul_mem hg hz) (H.inv_mem hg)
    · intro hx
      refine ⟨g⁻¹ * x * g, H.mul_mem (H.mul_mem (H.inv_mem hg) hx) hg, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
  rwa [hH] at h

end CFSG.Quasithin.H13.L1233
