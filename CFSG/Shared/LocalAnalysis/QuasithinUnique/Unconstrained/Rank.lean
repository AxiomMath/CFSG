module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.Rank
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2DihedralSylow

namespace CFSG.ComponentClassification.GSThmB.Catalog7Std
open CFSG
open Subgroup

public theorem card_le_four_of_sq_eq_one_psl2 {F : Type} [Field F] [Finite F]
    (hpp : GorensteinWalter.IsOddPrimePower (Nat.card F))
    (E : Subgroup (GorensteinWalter.PSL2 F)) (hE : ∀ x ∈ E, x * x = 1) : Nat.card E ≤ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE2 : IsPGroup 2 E := fun x => ⟨1, by
    rw [pow_one, pow_two]
    exact Subtype.ext (hE _ x.2)⟩
  obtain ⟨S, hES⟩ := hE2.exists_le_sylow
  obtain ⟨m, hm, ⟨eD⟩⟩ := GorensteinWalter.psl2_odd_hasDihedralSylowTwo_model F hpp S
  have h := QuasithinUnique.dihedral_card_le_four hm ((E.subgroupOf S).map eD.toMonoidHom)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [pow_two, ← map_mul]
      have : y * y = 1 := Subtype.ext (hE _ (mem_subgroupOf.mp hy))
      rw [this, map_one])
  rwa [QuasithinUnique.natCard_map_subgroupOf hES] at h

end CFSG.ComponentClassification.GSThmB.Catalog7Std
