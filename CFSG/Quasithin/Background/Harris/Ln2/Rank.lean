module

public import CFSG.Quasithin.Background.Harris.Ln2.Basic
public import CFSG.Quasithin.Background.Harris.Ln2.PermRank
public import CFSG.Quasithin.Background.Harris.Ln2.AutRank5
public import CFSG.Quasithin.Background.G116IISL42
public import CFSG.Quasithin.Background.G116IIInputs
public import CFSG.Quasithin.Background.Harris.OrdinaryProofs.OneCompActions

public section

namespace CFSG.Quasithin.G11.Harris.Ln2

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.Quasithin.Background.Harris.OrdinaryProofs

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem m_le_four [Finite V] {Γ A L : Subgroup (GLV V)} {m : ℕ} (h : OneCompSetting Γ A L m)
    (e : ↥L ≃* CFSG.Quasithin.B42Ln.G4) : m ≤ 4 := by
  obtain ⟨ι⟩ := CFSG.Quasithin.G11.sl42IsoA8
  exact G2.m_le_of_autRank h e (r := 4) fun B hc h2 =>
    card_le_sixteen_of_mulAut_alt8 ((specialLinearGroupEquivStatedSL 4 (ZMod 2)).trans ι) B hc h2

theorem m_le_seven [Finite V] {Γ A L : Subgroup (GLV V)} {m : ℕ} (h : OneCompSetting Γ A L m)
    (e : ↥L ≃* CFSG.Quasithin.JonesParshall.Curtis.G5) : m ≤ 7 :=
  G2.m_le_of_autRank h e (r := 7) fun B hc h2 => card_le_128_of_elemAbelian_aut5 B hc h2

end CFSG.Quasithin.G11.Harris.Ln2
