module

import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8P2S3B
import CFSG.GH74.AS16.Standard
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.GH74.GLS.Basic
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L6

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open scoped commutatorElement

section Gen

variable {G : Type} [Group G] [Finite G]

theorem normalizer_of_le_comp {H I J : Subgroup G} {c : G} (hI : IsCompIn H I) (hcH : c ∈ H)
    (hJq : IsQuasisimple ↥J) (hJI : J ≤ I) (hcJ : c ∈ normalizer (J : Set G)) :
    c ∈ normalizer (I : Set G) := by
  have hI' := P2S3.isCompIn_map_conj_of_mem hI hcH
  rcases AS16.isCompIn_commute hI hI' with h | h
  · exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h.symm
  · exfalso
    have hJc : J.map (MulAut.conj c).toMonoidHom = J :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hcJ
    have hJI' : J ≤ I.map (MulAut.conj c).toMonoidHom := by
      rw [← hJc]
      exact Subgroup.map_mono hJI
    have hcomm : ∀ a ∈ J, ∀ b ∈ J, a * b = b * a := by
      intro a ha b hb
      have h1 : ⁅a, b⁆ ∈ ⁅I, I.map (MulAut.conj c).toMonoidHom⁆ :=
        Subgroup.commutator_mem_commutator (hJI ha) (hJI' hb)
      rw [h, Subgroup.mem_bot, commutatorElement_def] at h1
      calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
        _ = b * a := by rw [h1, one_mul]
    have hperf : Group.IsPerfect ↥J := hJq.1
    have hbot : J = ⊥ := by
      have h1 : ⁅J, J⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
        (fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb => hcomm b hb a ha)
      exact (Subgroup.isPerfect_iff.mp hperf).symm.trans h1
    have : Nontrivial ↥J := CFSG.LocalCores.isQuasisimple_nontrivial hJq
    exact (Subgroup.nontrivial_iff_ne_bot J).mp this hbot

end Gen

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L6
