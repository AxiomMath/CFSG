module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveWeylE6QTwoDefs
public import CFSG.LocalAnalysis.StandardType.GGSixBstarNoOffenderExcWeyl
public import CFSG.GroupTheory.SupCommute
public import CFSG.LocalAnalysis.StandardType.GGSecFiveMaxJoin
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.RootSystem

variable {G : Type} [Group G] [Finite G]

theorem card_coxeterGroup_reindex {ι κ : Type} (M : CoxeterMatrix ι) (e : ι ≃ κ) :
    Nat.card (M.reindex e).Group = Nat.card M.Group :=
  Nat.card_congr (CoxeterMatrix.reindexGroupEquiv M e).toEquiv

omit [Finite G] in
theorem GGWeylOfType.weylReflectionGroup {p : ℕ} {Bs : Subgroup G} {ι : Type}
    {M : CoxeterMatrix ι} {A : Subgroup (MulAut ↥Bs)} (hM : GGIsWeylMatrix M)
    (h : GGWeylOfType p M A) : GGWeylReflectionGroup p A :=
  ⟨ι, M, hM, h⟩

theorem ggNbrSet_singleton {p : ℕ} {B : Subgroup G} {x : G} {D J : Subgroup G} {y : G}
    {K : Subgroup G} (h : GGNbr p B x D J y K) : GGNbrSet p B x D J {K} :=
  ⟨by simp, by
    intro K' hK'
    rw [Finset.mem_singleton] at hK'
    subst hK'
    exact ⟨y, h⟩⟩

end CFSG.StandardType

end
