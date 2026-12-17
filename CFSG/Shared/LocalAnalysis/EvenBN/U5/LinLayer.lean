module

public import CFSG.LocalAnalysis.EvenBN.U5.LinLayer
import CFSG.LocalAnalysis.EvenBN.U5.Sec3ProofNineSylow

namespace CFSG.LocalAnalysis.EvenBN.U5.Data
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
variable {G : Type} [Group G] [Finite G] {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData 2 f K} {d : Data G h}

public theorem lins2a_ker_central (hl : d.LinCtx) :
    ∀ k ∈ (linπ hl).ker, ∀ x : d.M₂, x * k = k * x := by
  intro k hk x
  rw [MonoidHom.mem_ker] at hk
  have hmem : (⟨(k : G), lin_M₂_le_H hl k.2⟩ : ↥d.s38dH) ∈ d.s38dO := by
    have h2 := congrArg Subtype.val hk
    exact (QuotientGroup.eq_one_iff _).1 h2
  have hk' : (k : G) ∈ (s39a1O d).map (s39a1H d).subtype :=
    Subgroup.mem_map.2 ⟨⟨(k : G), lin_M₂_le_H hl k.2⟩, hmem, rfl⟩
  apply Subtype.ext
  exact (hl.toCaseHyp.s39a1_odd (k : G) hk' (x : G) x.2).symm

end CFSG.LocalAnalysis.EvenBN.U5.Data
