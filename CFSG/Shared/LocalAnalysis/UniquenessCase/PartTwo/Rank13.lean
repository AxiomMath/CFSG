module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Rank13

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
variable {Q : Type} {S : Type} [Group Q] [Group S] [Finite Q] [Finite S]

omit [Finite S] in
public theorem map_opp_comap {ρ : Q →* S} (hρ : Function.Surjective ρ) (L : Subgroup S) :
    (Opp 2 (L.comap ρ)).map ρ = Opp 2 L := by
  unfold Opp
  rw [s13_pElementSubgroup_map Nat.prime_two,
    Subgroup.map_comap_eq_self_of_surjective hρ]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily
