module

public import Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.IsSubnormal

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isSubnormal_inf_centralizer {K Z Y : Subgroup G} (hZK : Z ≤ K) (hKY : K ≤ Y)
    (hZ : (Z.subgroupOf K).Normal) (hK : (K.subgroupOf Y).Normal) (c : Set G) :
    ((Z ⊓ Subgroup.centralizer c).subgroupOf (Y ⊓ Subgroup.centralizer c)).IsSubnormal := by
  have hMX : K ⊓ Subgroup.centralizer c ≤ Y ⊓ Subgroup.centralizer c :=
    inf_le_inf_right _ hKY
  refine isSubnormal_subgroupOf_of_normal_chain (inf_le_inf_right _ hZK) hMX ?_ ?_
  · rw [Subgroup.normal_subgroupOf_iff (inf_le_inf_right _ hZK)]
    intro d m hd hm
    obtain ⟨hdZ, hdc⟩ := Subgroup.mem_inf.mp hd
    obtain ⟨hmK, hmc⟩ := Subgroup.mem_inf.mp hm
    exact Subgroup.mem_inf.mpr
      ⟨(Subgroup.normal_subgroupOf_iff hZK).mp hZ d m hdZ hmK,
        mul_mem (mul_mem hmc hdc) (inv_mem hmc)⟩
  · rw [Subgroup.normal_subgroupOf_iff hMX]
    intro m x hm hx
    obtain ⟨hmK, hmc⟩ := Subgroup.mem_inf.mp hm
    obtain ⟨hxY, hxc⟩ := Subgroup.mem_inf.mp hx
    exact Subgroup.mem_inf.mpr
      ⟨(Subgroup.normal_subgroupOf_iff hKY).mp hK m x hmK hxY,
        mul_mem (mul_mem hxc hmc) (inv_mem hxc)⟩

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511
