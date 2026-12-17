module

public import CFSG.LocalAnalysis.EvenBN.U5.CaseBSharedParts
import CFSG.LocalAnalysis.EvenBN.U5.CaseBBasic

namespace CFSG.LocalAnalysis.EvenBN.U5.Data
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ABGLocalTools (IsSylowOf)
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G] {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData 2 f K} {d : Data G h}

public theorem sec312_exists_S (hp : d.CaseHyp) :
    ∃ S : Subgroup G, IsSylowOf 2 S d.L₂ ∧ d.P ≤ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPL := hp.hyp.P_le_L₂ hp.gms
  have hP2 : IsPGroup 2 (d.P.subgroupOf d.L₂) := d.isPGroup_P.comap_subtype
  obtain ⟨Q, hQ⟩ := hP2.exists_le_sylow
  exact ⟨(Q : Subgroup d.L₂).map d.L₂.subtype, ⟨Q, rfl⟩, fun x hx => ⟨⟨x, hPL hx⟩, hQ hx, rfl⟩⟩

end CFSG.LocalAnalysis.EvenBN.U5.Data
