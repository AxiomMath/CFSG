module

public import CFSG.LocalAnalysis.StandardType.FS81.S7E7Incl

public section

namespace CFSG.StandardType.FrameRoute.FS81

open CFSG.Open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.SeitzReduction CFSG.QuasithinUnique

local notation "GF₂" => GaloisField 2 1
local notation "tθ" => EPilot.pinnedElt Tag.E8 (highRoot Tag.E8) (1 : GaloisField 2 1)
local notation "sθ" => rootThree Tag.E8 (GaloisField 2 1) (highRoot Tag.E8)
local notation "Qθ" => EPilot.highRadical Tag.E8 (GaloisField 2 1)
local notation "Dθ" => EPilot.perpLevi Tag.E8 (GaloisField 2 1)

section E7Model


theorem mem_sup_of_conj_mem_embedding {G : Type} [Group G] {Y : Subgroup G} {b : G}
    (ι : adjointGroup .E8 GF₂ →* G) (hι : Function.Injective ι) (hrange : ι.range = Y)
    (hb : ι sθ = b) (hCb : Subgroup.centralizer ({b} : Set G) ≤ Y)
    (hfus : ∀ g : G, g * b * g⁻¹ ∈ Y → ∃ y ∈ Y, g * b * g⁻¹ = y * b * y⁻¹)
    {z : ↥(adjointGroup .E7 (ZMod 2))} (hz : ∃ m : ↥(adjointGroup .E8 GF₂), m * e7Incl z * m⁻¹ = sθ)
    {g : G} (hg : g ∈ Subgroup.centralizer ({ι tθ} : Set G))
    (hgz : g * ι (e7Incl z) * g⁻¹ ∈ (Dθ).map ι ⊔ (Qθ).map ι) : g ∈ (Dθ).map ι ⊔ (Qθ).map ι := by
  obtain ⟨m, hm⟩ := hz
  have hz' : ∃ y ∈ Y, ι (e7Incl z) = y * b * y⁻¹ := by
    refine ⟨ι m⁻¹, ?_, ?_⟩
    · rw [← hrange]
      exact ⟨m⁻¹, rfl⟩
    · have hconj : ι (e7Incl z) = ι m⁻¹ * b * (ι m⁻¹)⁻¹ := by
        have hz'' : e7Incl z = m⁻¹ * sθ * m := by
          calc e7Incl z = m⁻¹ * (m * e7Incl z * m⁻¹) * m := by group
            _ = m⁻¹ * sθ * m := by rw [hm]
        rw [hz'']
        simp only [map_mul, map_inv, hb]
        group
      exact hconj
  have hDY : (Dθ).map ι ≤ Y := by
    rw [← hrange]
    exact Subgroup.map_le_range ι Dθ
  have hQY : (Qθ).map ι ≤ Y := by
    rw [← hrange]
    exact Subgroup.map_le_range ι Qθ
  have hsupY : (Dθ).map ι ⊔ (Qθ).map ι ≤ Y := sup_le hDY hQY
  have hgY : g ∈ Y :=
    mem_of_conj_mem_of_centralizer_le_aux hCb hfus hz' (hsupY hgz)
  have hgmap : g ∈ (Subgroup.centralizer ({tθ} : Set ↥(adjointGroup .E8 GF₂))).map ι := by
    rw [← map_cent_single ι hι tθ]
    exact ⟨hg, by rw [hrange]; exact hgY⟩
  rw [(centralizer_pinnedElt_highRoot_E8 (K := GF₂)).1, Subgroup.map_sup] at hgmap
  simpa [sup_comm] using hgmap

end E7Model

end CFSG.StandardType.FrameRoute.FS81

end
