module

public import CFSG.Assembly.LargeEvenDefs
public import CFSG.Open.Defs
import CFSG.LocalAnalysis.SeitzReduction.F4PilotCatTypeDet
import CFSG.LocalAnalysis.StandardType.Marking

namespace CFSG.StandardType.SCFourCover
open CFSG
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Open

public theorem ordTwistedA_five_dvd_card_of_marking {R : Type} [Group R] {J : Subgroup R} {n : ℕ}
    (hmark : LargeEvenMarking ↥J (fun lab' _ _ _ _ _ => lab' = ⟨.twA, 5, n⟩)) :
    1 ≤ n ∧ ordTwistedA 5 (2 ^ n) ∣ Nat.card R := by
  obtain ⟨lab, hlab, R', _, I', F', θ, -, -, rfl, hM⟩ :=
    largeEvenMarking_exists_markedModel hmark
  have hM' : LieModel R' .PSU 6 2 n := hM
  have hc : Nat.card R' = ordTwistedA 5 (2 ^ n) :=
    CFSG.SeitzReduction.F4Pilot.card_eq_evenLieOrder hM'
  refine ⟨hlab.1, ?_⟩
  rw [← hc, ← Nat.card_congr θ.toEquiv]
  exact (Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_subgroup_dvd_card J)

end CFSG.StandardType.SCFourCover
