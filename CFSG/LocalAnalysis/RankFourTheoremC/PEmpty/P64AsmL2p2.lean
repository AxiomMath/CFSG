module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64AsmTwoDefs
public import CFSG.LocalAnalysis.AGLEmbedding.LinTwoAutCard
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

open CFSG.AGLEmbedding Subgroup

namespace P64Asm

end P64Asm

theorem kdI278L2p2_holds : KDI278L2p2 := by
  intro p hp hp5 Z _ _ K hKn hK hcen Q
  obtain ⟨hfact, ⟨e⟩⟩ := hK
  have hinj : Function.Injective
      (((MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := K))) :
        Z →* MulAut (PSL2GF p 2)) :=
    (MulAut.congr e).injective.comp (EvenSporadicStandard.HSStd.InvCent.Harris.conjNormal_injective hcen)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hA := kFactL2AutPCard p 2 (by omega) (by omega)
    ((Q : Subgroup Z).map ((MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := K))))
    (Q.isPGroup.map _)
  rw [Subgroup.card_map_of_injective hinj, hk] at hA
  have hcop : Nat.Coprime (p ^ k) 2 :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
  have hdvd : Nat.card (Q : Subgroup Z) ∣ p ^ 2 := by
    rw [hk]
    exact hcop.dvd_of_dvd_mul_right hA
  exact isMulCommutative_of_card_dvd_sq hp hdvd

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
