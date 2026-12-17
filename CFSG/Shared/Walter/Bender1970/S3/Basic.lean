module

public import CFSG.Goldschmidt.BasicG
public import CFSG.Walter.Bender1970.S3.Setup
import CFSG.Walter.Bender1970.S3.Basic

namespace CFSG.Goldschmidt.G73
variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {A : Subgroup G}

public theorem le_of_mem_benderM (hG : GoldSetting G S A) {a : G} (ha : a ∈ A) {H : Subgroup G}
    (hH : H ∈ CFSG.Walter.benderM a) : A ≤ H := by
  have hab := hG.elem.1
  refine fun b hb => CFSG.Walter.centralizer_le_of_mem_benderM hH ?_
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hab.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩))

end CFSG.Goldschmidt.G73
