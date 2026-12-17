
module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.InA3Conj
public import CFSG.Quasithin.Background.C1GNC128
public import CFSG.Quasithin.Background.C2Aux
public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesExtraBasic

public section

namespace CFSG.QuasithinUnique

open CFSG.Open CFSG.Quasithin

namespace L238

variable {G : Type} [Group G]

theorem isChiBlock_conj {X L : Subgroup G} (hL : IsChiBlock X L) {s : G} (hs : s ∈ X) :
    IsChiBlock X (L.map (MulAut.conj s).toMonoidHom) := by
  obtain ⟨hb, htype⟩ := hL
  refine ⟨CFSG.Quasithin.IsBlock2.conjByElt_of_mem hb hs, ?_⟩
  rcases htype with ⟨n, hn, hlin⟩ | ⟨m, hm, hm3, halt⟩
  · exact Or.inl ⟨n, hn, Lin2.IsLin2Type.map_equiv hlin (MulAut.conj s)⟩
  · exact Or.inr ⟨m, hm, hm3, AppCS2.isAltType_map_equiv halt (MulAut.conj s)⟩

theorem mem_chiBlocksOutside_conj {X T M L : Subgroup G} (hTX : T ≤ X) (hTM : T ≤ M)
    (hL : L ∈ C1GN.chiBlocksOutside X T M) {s : G} (hs : s ∈ T) :
    L.map (MulAut.conj s).toMonoidHom ∈ C1GN.chiBlocksOutside X T M := by
  obtain ⟨hchi, hJ, hLM⟩ := hL
  refine ⟨isChiBlock_conj hchi (hTX hs), ?_, ?_⟩
  · have hJs : (thompsonJ T).map (MulAut.conj s).toMonoidHom = thompsonJ T :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp
        (GammaExtra.normalizer_le_normalizer_thompsonJ T (Subgroup.le_normalizer hs))
    calc ⁅L.map (MulAut.conj s).toMonoidHom, thompsonJ T⁆
        = ⁅L.map (MulAut.conj s).toMonoidHom, (thompsonJ T).map (MulAut.conj s).toMonoidHom⁆ := by
          rw [hJs]
      _ = (⁅L, thompsonJ T⁆).map (MulAut.conj s).toMonoidHom :=
          (Subgroup.map_commutator _ _ _).symm
      _ = L.map (MulAut.conj s).toMonoidHom := by rw [hJ]
  · intro hle
    apply hLM
    intro x hx
    have h1 : s * x * s⁻¹ ∈ M := hle ⟨x, hx, rfl⟩
    have hsM : s ∈ M := hTM hs
    have h2 := M.mul_mem (M.mul_mem (M.inv_mem hsM) h1) hsM
    simpa [mul_assoc] using h2

end L238

end CFSG.QuasithinUnique

end

namespace CFSG.QuasithinUnique.A5.G3
open CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isChi0Block_conj {X L : Subgroup G} (hL : IsChi0Block X L) {s : G} (hs : s ∈ X) :
    IsChi0Block X (L.map (MulAut.conj s).toMonoidHom) := by
  obtain ⟨hb, htype⟩ := hL
  refine ⟨CFSG.Quasithin.IsBlock2.conjByElt_of_mem hb hs, ?_⟩
  rcases htype with ⟨n, hn, hlin⟩ | h3 | h5
  · exact Or.inl ⟨n, hn, Lin2.IsLin2Type.map_equiv hlin (MulAut.conj s)⟩
  · exact Or.inr (Or.inl (AppCS2.isAltType_map_equiv h3 (MulAut.conj s)))
  · exact Or.inr (Or.inr (AppCS2.isAltType_map_equiv h5 (MulAut.conj s)))

end CFSG.QuasithinUnique.A5.G3
