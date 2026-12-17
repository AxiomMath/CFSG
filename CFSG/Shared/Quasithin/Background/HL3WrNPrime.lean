module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule
public import CFSG.Quasithin.Background.HL3WrModel
import CFSG.CharacterTheory.Semidihedral.CyclicPairFrattini
import CFSG.Quasithin.Background.HL3WrNPrime

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21
open CFSG.Quasithin
open CFSG.Quasithin.H
open CFSG.Quasithin.H.L3Wr
open CFSG.Quasithin.H13
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem card_mbar_dvd_of_realizes {D : Data G} {V₀ V : Subgroup G} {hV : IsElemAbelian 2 V}
    {A : Subgroup (MulAut (Vtil V₀ V hV))}
    (hT : (tensorPairModel SL32 SL32).RealizesMod A)
    (hnorm : Mbar D.M V₀ V hV ≤ normalizer (A : Set (MulAut (Vtil V₀ V hV)))) :
    Nat.card (Mbar D.M V₀ V hV) ∣ 2 * 168 ^ 2 := by
  obtain ⟨e, he⟩ := CFSG.Quasithin.H.L3Wr.exists_model hT
  have h2 : (Mbar D.M V₀ V hV).map (CFSG.Quasithin.H.congrHom e) ≤
      CFSG.Quasithin.H.L3Wr.norm := by
    have h3 : (Subgroup.normalizer (A : Set (MulAut (Vtil V₀ V hV)))).map
        (CFSG.Quasithin.H.congrHom e) =
        Subgroup.normalizer (A.map (CFSG.Quasithin.H.congrHom e)) :=
      Subgroup.map_equiv_normalizer_eq A (MulAut.congr e)
    have h4 := (Subgroup.map_mono (f := CFSG.Quasithin.H.congrHom e) hnorm).trans
      (le_of_eq h3)
    have h5 := congrArg (fun P : Subgroup (MulAut CFSG.Quasithin.H.L3Wr.WMod) =>
      Subgroup.normalizer (P : Set (MulAut CFSG.Quasithin.H.L3Wr.WMod))) he
    exact h4.trans (le_of_eq h5)
  have hd : Nat.card (Mbar D.M V₀ V hV) ∣ Nat.card CFSG.Quasithin.H.L3Wr.norm := by
    rw [← CFSG.Quasithin.H.card_map_congrHom e (Mbar D.M V₀ V hV)]
    exact Subgroup.card_dvd_of_le h2
  rwa [CFSG.Quasithin.H.L3Wr.card_norm] at hd

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21
