module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1SporLie
public import CFSG.ClassicalInvolution.SolvableCase.SL2Three
public import CFSG.GH74.GLS.IVK.Lifted.SL2KGroup

public section

namespace CFSG.ComponentClassification.HarrisLit.T1.SporRow

open CFSG Subgroup
open scoped MatrixGroups


theorem oddLieOrder_of_isMTypeSchur {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {L : Type} [Group L]
    (hperf : Group.IsPerfect L) (hM : IsMTypeSchur p L) :
    OddLieOrder (Nat.card (L ⧸ Open.fusionZStar L)) := by
  rcases hM with ⟨-, ⟨τ, n, f, hm⟩, -, -⟩ | ⟨-, ⟨e⟩⟩
  · exact oddLieOrder_of_lieModel hp hp2 hm
  · exfalso
    have := hperf
    have hperfQ : Group.IsPerfect (L ⧸ pPrimeCore 2 L) :=
      Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (pPrimeCore 2 L))
        (QuotientGroup.mk'_surjective (pPrimeCore 2 L))
    have := hperfQ
    exact OddStandard.HigherRank.F3.not_isPerfect_sl2_zmod3
      (Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective)

end CFSG.ComponentClassification.HarrisLit.T1.SporRow
