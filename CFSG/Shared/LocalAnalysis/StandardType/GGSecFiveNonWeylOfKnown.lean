module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyA11
public import CFSG.LocalAnalysis.StandardType.GGTPNNarrow
import CFSG.LocalAnalysis.StandardType.GGSecFiveNonWeylOfKnown

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Open

public theorem hasLabel_J_of_a11Config_narrow (hRig : GGLabelRigidInput) (hTCJ : GGTCJKnown)
    (hTP : GGNbrTablePNbrInputOn GGRegimeA11) {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G}
    {x : G} {L D J : Subgroup G} (hcfg : GGConfig p B Bs x L D J)
    (hInn : GGInnerDiagAll p B Bs x L D J) (hA : GGSecFiveA11ConfigWide p B Bs x L D J) :
    LargeEvenInLambda2 ⟨.A, 2, 3⟩ ∧ GGHasLabel ⟨.A, 2, 3⟩ (J ⧸ Subgroup.center J) := by
  obtain ⟨rfl, -, y, K, hnb, hKmod⟩ := hA
  obtain ⟨lab, labJ, hlab, hsplit, -, hlabJ, hdvd, hhasJ⟩ := ggNbr_label_J_of_tcj hTCJ hcfg hnb
  have h3 : 3 ∣ lab.n := largeEvenSplit_seven_dvd hsplit
  have hn1 : 1 ≤ lab.n := hlab.1
  have hKmod' : StatedClassicalModel (K ⧸ Subgroup.center K) .PSL (8 + 1) 2 1 := hKmod
  have hhasK : GGHasLabel ⟨.A, 8, 1⟩ (K ⧸ Subgroup.center K) := ggHasLabel_typeA hKmod'
  obtain ⟨jlab, klab, hjΛ, hkΛ, hrow, hhasJ1, hhasK1⟩ :=
    hTP G 7 B Bs x L D J y K hcfg hInn.1 (hInn.2 y K hnb) hnb labJ ⟨.A, 8, 1⟩ hlabJ
      largeEvenInLambda2_a8 (Or.inl ⟨rfl, rfl⟩) hhasJ hhasK
  rcases ggLabelIso_typeA_cases hRig (r := 8) (f := 1) (by norm_num) hkΛ largeEvenInLambda2_a8
      hhasK1 hhasK with rfl | ⟨h83, -⟩
  · obtain ⟨t, r, n⟩ := jlab
    rcases ggTablePRow_a8_left hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hjΛ, hhasJ1⟩
    · exfalso
      rcases ggLabelIso_typeA_cases hRig (r := 5) (f := 1) (by norm_num) hlabJ hjΛ hhasJ hhasJ1
        with rfl | ⟨h53, -⟩
      · have := Nat.le_of_dvd one_pos hdvd
        omega
      · omega
  · omega

end CFSG.StandardType
