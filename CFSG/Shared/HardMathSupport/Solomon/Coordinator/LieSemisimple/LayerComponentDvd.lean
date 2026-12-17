module

public import CFSG.Open.GLADefs
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerComponentDvd

namespace CFSG.LocalAnalysis.GLTheoremA.S265G
open CFSG.Open

public theorem glaPLayer_ne_bot_of_le_layer {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {X P : Subgroup G} (hP : P ≤ GLALayer X) (hpP : p ∣ Nat.card P) : GLAPLayer p X ≠ ⊥ := by
  obtain ⟨J, hJ, hpJ⟩ := CFSG.exists_glaPComponent_dvd_card_of_dvd_card_glaLayer hp
    (hpP.trans (Subgroup.card_dvd_of_le hP))
  intro hbot
  have hle : J ≤ GLAPLayer p X := le_sSup hJ
  rw [hbot, le_bot_iff] at hle
  rw [hle, Subgroup.card_bot] at hpJ
  exact hp.one_lt.ne' (Nat.dvd_one.1 hpJ)

end CFSG.LocalAnalysis.GLTheoremA.S265G
