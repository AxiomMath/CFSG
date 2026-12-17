module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)

variable {S : Type} [Group S]

theorem chevToolsY_inner_inf_centralizer (hS : Subgroup.center S = ⊥) (β : MulAut S) :
    inner S ⊓ Subgroup.centralizer ({β} : Set (MulAut S)) =
      (fixSubgroup β).map (MulAut.conj : S →* MulAut S) := by
  ext x
  constructor
  · rintro ⟨hxinner, hxcent⟩
    obtain ⟨s, rfl⟩ := hxinner
    have hxcent' : MulAut.conj s ∈ Subgroup.centralizer ({β} : Set (MulAut S)) := hxcent
    rw [Subgroup.mem_centralizer_singleton_iff] at hxcent'
    have key : β * MulAut.conj s * β⁻¹ = MulAut.conj s := by
      rw [← hxcent', mul_inv_cancel_right]
    have h' : MulAut.conj (β s) = MulAut.conj s :=
      (mul_conj_mul_inv β s).symm.trans key
    have hfix : β s = s := conj_inj_of_center_bot hS h'
    exact Subgroup.mem_map.mpr
      ⟨s, (CFSG.HardMathSupport.Solomon.Coordinator.mem_fixSubgroup).mpr hfix, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hfix : β s = s := (CFSG.HardMathSupport.Solomon.Coordinator.mem_fixSubgroup).mp hs
    have key : β * MulAut.conj s * β⁻¹ = MulAut.conj s := by
      rw [mul_conj_mul_inv, hfix]
    refine Subgroup.mem_inf.mpr
      ⟨MonoidHom.mem_range.mpr ⟨s, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    exact (mul_inv_eq_iff_eq_mul.mp key).symm

theorem chevToolsY_isSimpleGroup_inner [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a) :
    IsSimpleGroup ↥(inner S) :=
  MulEquiv.isSimpleGroup
    (MonoidHom.ofInjective (conj_inj_of_center_bot (center_eq_bot_of_nonabelian hnonab))).symm

theorem chevToolsY_nonabelian_inner [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a) :
    ∃ a b : ↥(inner S), a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := hnonab
  have hinj := conj_inj_of_center_bot (center_eq_bot_of_nonabelian ⟨a, b, hab⟩)
  refine ⟨(MonoidHom.ofInjective hinj) a, (MonoidHom.ofInjective hinj) b, fun h => hab ?_⟩
  apply (MonoidHom.ofInjective hinj).injective
  rw [map_mul, map_mul]
  exact h

theorem chevToolsY_isCatalogGroup_inner [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a)
    (h : CFSG.Open.IsCatalogGroup S) : CFSG.Open.IsCatalogGroup ↥(inner S) := by
  obtain ⟨i, ⟨f⟩⟩ := h
  exact ⟨i, ⟨(MonoidHom.ofInjective (conj_inj_of_center_bot
    (center_eq_bot_of_nonabelian hnonab))).symm.trans f⟩⟩

end CFSG.LocalAnalysis.GLTheoremA
