module

public import CFSG.Quasithin.EmptyFaithful.S146B0

public section

namespace CFSG.Quasithin.GoldS146R

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

structure Ctx146 {G : Type} [Group G] [Finite G] (T M K : Subgroup G) : Prop where
  setting : Setting146 G T M
  htm : IsHTM T M (K ⊔ T)
  comp : K ∈ cComp (K ⊔ T)
  norm : T ≤ Subgroup.normalizer (K : Set G)
  simple : IsSimpleGroup (KBar K)
  borel : K ⊓ Subgroup.normalizer ((T ⊓ K : Subgroup G) : Set G) ≤ M

section Ctx

variable {G : Type} [Group G] [Finite G] {T M K : Subgroup G}

theorem Ctx146.le_M (c : Ctx146 T M K) : T ≤ M := c.setting.hyp.m_max.1.2

theorem Ctx146.sylow (c : Ctx146 T M K) : IsSylowTwoOf T (K ⊔ T) :=
  isSylowTwoOf_of_quasithinIsSylowTwo c.setting.hyp.sylow le_sup_right

theorem Ctx146.sylow_inf (c : Ctx146 T M K) : IsSylowTwoOf (T ⊓ K) K :=
  L246C127.isSylowTwoOf_inf_of_isSubnormal' (subnormal_of_mem_cComp c.comp) c.sylow

theorem Ctx146.pCore_le (c : Ctx146 T M K) : pCoreOf 2 K ≤ T ⊓ K :=
  F53Push.pCoreOf_le_of_sylow c.sylow_inf

theorem Ctx146.le_H (_c : Ctx146 T M K) : K ≤ K ⊔ T := le_sup_left

end Ctx

section Hstar

variable {G : Type} [Group G] [Finite G] {T M : Subgroup G}

end Hstar

end CFSG.Quasithin.GoldS146R
