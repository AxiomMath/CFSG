module

public import CFSG.GH74.Defs
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.GH74.Generic.S1.Exo

open CFSG Subgroup

theorem nb_center_eq_pCore {K : Type} [Group K] [Finite K] (hq : IsQuasisimple K)
    (hZ : IsPGroup 2 ↥(center K)) : center K = pCore 2 K := by
  refine le_antisymm (le_sSup ⟨inferInstance, hZ⟩) ?_
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hq (pCore_normal (p := 2) (G := K))
      with h | h
  ·
    exfalso
    have hP : IsPGroup 2 K := fun g => by
      obtain ⟨n, hn⟩ := pCore_isPGroup (p := 2) (G := K) ⟨g, h ▸ Subgroup.mem_top g⟩
      exact ⟨n, by simpa using congrArg Subtype.val hn⟩
    have : Nontrivial K := CFSG.LocalCores.isQuasisimple_nontrivial hq
    have : Group.IsPerfect K := hq.1
    exact Group.IsPerfect.not_isNilpotent (G := K) hP.isNilpotent
  · exact h

theorem nb_nonempty_mulEquiv_centralizerBar {K : Type} [Group K] [Finite K] {w : K}
    (hw : w ∈ center K) (hO : pPrimeCore 2 K = ⊥) : Nonempty (K ≃* CentralizerBar w) := by
  have hC : centralizer ({w} : Set K) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.2 (Set.singleton_subset_iff.2 hw)
  let e : ↥(centralizer ({w} : Set K)) ≃* K :=
    MulEquiv.ofBijective (centralizer ({w} : Set K)).subtype
      ⟨Subgroup.subtype_injective _, fun x => ⟨⟨x, by rw [hC]; exact mem_top x⟩, rfl⟩⟩
  have hbot : pPrimeCore 2 ↥(centralizer ({w} : Set K)) = ⊥ := by
    have h := pPrimeCore_map_iso 2 e
    rw [hO] at h
    exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).1 h
  exact ⟨e.symm.trans (MulEquiv.ofBijective (QuotientGroup.mk' _)
    ⟨by rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hbot],
      QuotientGroup.mk'_surjective _⟩)⟩

end CFSG.GH74.Generic.S1.Exo
