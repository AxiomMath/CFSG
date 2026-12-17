module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.BarOutInner
public import CFSG.Quasithin.Background.F1Models

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barAction_eq_conj_mk {K : Subgroup G} {y : G} (hyK : y ∈ K) :
    barAction K ⟨y, Subgroup.le_normalizer hyK⟩ =
      MulAut.conj (QuotientGroup.mk ⟨y, hyK⟩) := by
  apply MulEquiv.ext
  intro x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  rw [barAction_mk, MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.UC22
