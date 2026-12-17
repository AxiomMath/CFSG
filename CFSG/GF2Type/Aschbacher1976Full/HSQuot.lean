module

public import CFSG.GF2Type.Aschbacher1976Full.WidthCore
import CFSG.Shared.GF2Type.Aschbacher1976Full.Defs

public section

namespace CFSG.GF2Type.Aschbacher1976Full.HS

open CFSG CFSG.Blueprint

variable {G : Type} [Group G] [Finite G]

instance Fz_subgroupOf_normal (z : G) : ((Fz z).subgroupOf (Hz z)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  simpa using LeafQ8.Fz_conj_mem g.2 hn

abbrev Qbar (z : G) : Type := ↥(Hz z) ⧸ (Fz z).subgroupOf (Hz z)

@[expose] def qmk (z : G) : ↥(Hz z) →* Qbar z := QuotientGroup.mk' _

omit [Finite G] in
theorem qmk_eq_one_iff (z : G) (h : ↥(Hz z)) : qmk z h = 1 ↔ (h : G) ∈ Fz z := by
  simp [qmk, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

omit [Finite G] in
theorem qmk_surjective (z : G) : Function.Surjective (qmk z) := QuotientGroup.mk'_surjective _

omit [Finite G] in
theorem ker_qmk (z : G) : (qmk z).ker = (Fz z).subgroupOf (Hz z) := by
  ext h
  rw [MonoidHom.mem_ker, qmk_eq_one_iff, Subgroup.mem_subgroupOf]

end CFSG.GF2Type.Aschbacher1976Full.HS
