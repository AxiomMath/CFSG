module

public import CFSG.Quasithin.Vol2.GoldschmidtF431D4YAmalgam

public section

namespace CFSG.Quasithin.D4Hex

open CFSG.LargeExtraspecial.S63 CFSG.Quasithin


theorem mem_d4N_of_normalizes {g : D} (hg : ∀ v ∈ d4V, g * v * g⁻¹ ∈ d4V) : g ∈ d4N := by
  classical
  rw [mem_d4N_iff, smul_line0]
  have hsub : line0.image (act g) ⊆ line0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    apply mem_line0_of_zElt_mem_V
    rw [zElt_act]
    exact hg _ (zElt_mem_V hp)
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ (act g).injective])

end CFSG.Quasithin.D4Hex
