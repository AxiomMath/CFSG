module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
public import CFSG.Quasithin.Background.A4Defs

namespace CFSG.Quasithin.ASInputs.C113
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem L_le_normalizer_blockQ (L : Subgroup G) :
    L ≤ Subgroup.normalizer ((blockQ L : Subgroup G) : Set G) :=
  CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 L

end CFSG.Quasithin.ASInputs.C113

namespace CFSG.Quasithin.C1Pack
open CFSG.QuasithinUnique
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem isShort2_eq_oTwoUpper {L : Subgroup G} (hL : IsShort2 L) : L = oTwoUpper L := by
  have hN : ((oTwoUpper L).subgroupOf L).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (oTwoUpper_le L)).mpr
      (le_normalizer_oTwoUpper L)
  have h2 : IsPGroup 2 (↥L ⧸ (oTwoUpper L).subgroupOf L) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper L x.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      simpa using hk
  exact le_antisymm (Subgroup.subgroupOf_eq_top.mp (hL.1 _ h2)) (oTwoUpper_le L)

end CFSG.Quasithin.C1Pack

namespace CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem blockQ_le_L (L : Subgroup G) : blockQ L ≤ L := CFSG.LieType.BorelTits.pCoreOf_le 2 L

end CFSG.Quasithin
