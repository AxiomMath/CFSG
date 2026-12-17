module

public import CFSG.GF2Type.Aschbacher1976Full.Defs
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.GF2Type.Aschbacher1976Full.LeafQ8
open CFSG
variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
public theorem Fz_conj_mem {h f : G} (hh : h ∈ Hz z) (hf : f ∈ Fz z) : h * f * h⁻¹ ∈ Fz z := by
  obtain ⟨f', hf', rfl⟩ := hf
  exact ⟨⟨h, hh⟩ * f' * ⟨h, hh⟩⁻¹,
    (CFSG.LocalCores.generalized_fitting_characteristic).2.conj_mem f' hf' ⟨h, hh⟩, rfl⟩

end CFSG.GF2Type.Aschbacher1976Full.LeafQ8
