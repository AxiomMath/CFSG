module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3PocketLemmas
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Statements
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec123_inFStar_of_isL29 {J : Subgroup G} (hq : IsQuasisimple ↥J) (h : IsL29 J) :
    InFStar J :=
  Or.inr ⟨hq, Or.inl h⟩

theorem sec123_comp [Finite G] {t s : G} {L : Subgroup G} (h36 : Asc82Lemma36)
    (h63 : Asc82Lemma63) (hH : Asc82Hyp62 G) (hS : Sec3SettingLB G t L)
    (hs : orderOf s = 2) (hts : t * s = s * t)
    (hJ : IsComponentIn (layerCent L s) (L ⊓ centralizer ({s} : Set G)))
    (hJ29 : IsL29 (layerCent L s)) :
    ∃ I : Subgroup G, InC I ∧ InFStar I ∧
      centralizer ({s} : Set G) ≤ normalizer (I : Set G) := by
  have hnorm := conjugate_eq_self_of_lemma36 h36 hS
  have hLt : L ≤ centralizer ({t} : Set G) := hS.component.le
  have hJ2 : IsComponentIn (layerCent L s) (centralizer ({t, s} : Set G)) := by
    rw [l5_centralizer_pair]
    exact IsComponentIn.of_normal_inf_centralizer hLt hnorm hJ
  have hJF : InFStar (layerCent L s) := sec123_inFStar_of_isL29 hJ.isQuasisimple hJ29
  obtain ⟨K, hK, hle⟩ := hS.lBalance t s hS.involution hs hts _ hJ2
  have hKF : InFStar K := hS.a2 t s hS.involution hs hts _ K hJ2 hK hle hJF
  refine ⟨K, ⟨s, hs, hK⟩, hKF, ?_⟩
  intro c hc
  have hc' : IsComponentIn (CFSG.conjugate K c) (centralizer ({s} : Set G)) :=
    hK.conjugate hc
  exact CGT.PushingUpLit.Glue.mem_normalizer_of_conjugate_eq'
    (h63 G t L hS hH s hs _ _ hc' (hKF.conjugate c) hK hKF)

end CFSG.OddStandard.SmallF3.Omega
