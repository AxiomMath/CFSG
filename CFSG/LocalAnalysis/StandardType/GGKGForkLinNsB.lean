module

public import CFSG.LocalAnalysis.StandardType.GGKGForkLinNsA
public import CFSG.LocalAnalysis.StandardType.GGNbrFrameOneLinearLabel
public import CFSG.LocalAnalysis.StandardType.GGSpNonsplitFrameTorus
public import CFSG.LocalAnalysis.StandardType.GGTableBTypeATransport
public import CFSG.LocalAnalysis.StandardType.GGTableBNbrInnerLinearNonsplit

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.LocalAnalysis.ComponentInitial.LinearFlag SpCoord Multiplicative


theorem ggKGLn_signedEltSC_projectiveSL {d p : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (hpK0 : (p : K) ≠ 0) (hpq : p ∣ Nat.card K + 1)
    (hd : 0 < d) : GGTorusSignedEltSC p (projectiveSL d K) := by
  have : Nonempty K := ⟨0⟩
  have hpK' : ¬ p ∣ Nat.card K - 1 := SpNS.not_dvd_card_sub_one hp hp2 hpq
  refine ggKGLn_signedEltSC_of_centralQuotient hp (proj d K) (proj_surjective d K) ?_ ?_
    (ggKGLn_signedEltSC_specialLinear hp hp2 hpK0 hpq)
  · intro g hg
    rw [← scalars_eq_center]
    exact proj_eq_one_iff.mp hg
  · intro h
    exact hpK' (h.trans (card_center_specialLinear_dvd hd))

theorem ggKGLn_signedEltSC_linearNonsplit {d p : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (hpK0 : (p : K) ≠ 0) (hpq : p ∣ Nat.card K + 1) (hd : 0 < d) :
    GGTorusSignedEltSC p (LargeEvenProj (LargeEvenSLGroup (Fin d) K)) :=
  ggTorusSignedEltSC_of_mulEquiv (TypeA.recipeEquiv d K)
    (ggKGLn_signedEltSC_projectiveSL hp hp2 hpK0 hpq hd)

end CFSG.StandardType
