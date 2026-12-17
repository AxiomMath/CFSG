module

public import CFSG.LieType.Chevalley.E7SupportedBruhatTorus
public import CFSG.LieType.Chevalley.KernelComponentRoots
public import CFSG.LieType.Chevalley.LangRootRankOne
import CFSG.LieType.Chevalley.LangRootRankOneTorus

namespace CFSG.ComponentClassification.Burgoyne.E2.TwE7
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {M : Type} [Field M]

public theorem torusRootChar_rootTorusSL2 {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (c : Mˣ)
    (j : Fin τ.rank) :
    torusRootChar (rootTorusSL2 τ M β c) (Pi.single j 1) =
      ((c ^ corootPair β (Pi.single j 1) : Mˣ) : M) := by
  obtain ⟨-, -, -, -, h5, -⟩ := exceptional_Lang_root_rank_one_torus_transport τ M hβ
  exact torusRootChar_eq_of_apply (isRoot_single τ j) ((h5 c).2 _ (isRoot_single τ j))

end CFSG.ComponentClassification.Burgoyne.E2.TwE7
