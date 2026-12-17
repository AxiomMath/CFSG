module

public import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.LocalComponents

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.isComponentOf_conj_aux {J : Subgroup K} (hJ : IsComponentOf J ⊤) (k : K) :
    IsComponentOf (J.map (MulAut.conj k).toMonoidHom) ⊤ := by
  refine CFSG.ComponentClassification.LocalComponents.image hJ
    (MulAut.conj k).toMonoidHom (MulAut.conj k).surjective ?_
  intro hle
  have hker : (MulAut.conj k).toMonoidHom.ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff (MulAut.conj k).toMonoidHom).mpr (MulAut.conj k).injective
  have hJbot : J = ⊥ := le_antisymm (hker ▸ hle) bot_le
  exact (Subgroup.nontrivial_iff_ne_bot J).mp
    (CFSG.ComponentClassification.Quasisimple.nontrivial hJ.2.2) hJbot

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem commute_of_isComponentOf_ne {K L : Subgroup X} (hK : IsComponentOf K ⊤)
    (hL : IsComponentOf L ⊤) (hne : K ≠ L) : ∀ x ∈ K, ∀ y ∈ L, x * y = y * x := by
  intro x hx y hy
  have hcomm := CFSG.ComponentClassification.LocalComponents.commute_of_ne K L hK hL hne
  exact (mem_centralizer_iff.1 ((commutator_eq_bot_iff_le_centralizer.1 hcomm) hx) y hy).symm

end CFSG.LocalAnalysis.RankThreeTheoremC
