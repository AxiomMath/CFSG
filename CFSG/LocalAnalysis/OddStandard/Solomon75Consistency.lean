module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Reduction
public import CFSG.GH74.GLS.Stage12.McLCover
public import CFSG.Sporadic.Recognition.McLCentralizerCert
public import CFSG.Sporadic.Schreier.LyOuter
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.GH74.GLS

theorem self_mem_centralizer {G : Type*} [Group G] (t : G) : t ∈ centralizer ({t} : Set G) :=
  mem_centralizer_singleton_iff.2 rfl

theorem isDoubleCoverOfAlt_of_cover {G : Type} [Group G] {t : G} (ht : orderOf t = 2) {n : ℕ}
    (hn : 5 ≤ n) (hperf : Group.IsPerfect ↥(centralizer ({t} : Set G)))
    (hZ : center ↥(centralizer ({t} : Set G)) =
      zpowers (⟨t, self_mem_centralizer t⟩ : ↥(centralizer ({t} : Set G))))
    (hq : Nonempty (↥(centralizer ({t} : Set G)) ⧸
      zpowers (⟨t, self_mem_centralizer t⟩ : ↥(centralizer ({t} : Set G))) ≃*
        alternatingGroup (Fin n))) :
    IsDoubleCoverOfAlt ↥(centralizer ({t} : Set G)) n := by
  obtain ⟨e₀⟩ := hq
  have e : ↥(centralizer ({t} : Set G)) ⧸ center ↥(centralizer ({t} : Set G)) ≃*
      alternatingGroup (Fin n) := (QuotientGroup.quotientMulEquivOfEq hZ).trans e₀
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  refine ⟨⟨hperf, e.isSimpleGroup, ?_⟩, ?_⟩
  · obtain ⟨a, b, hab⟩ := alternatingGroup_nonabelian (by omega : 4 ≤ n)
    refine ⟨e.symm a, e.symm b, fun h => hab ?_⟩
    have := congrArg e h
    simpa only [map_mul, MulEquiv.apply_symm_apply] using this
  · refine ⟨?_, ⟨e⟩⟩
    rw [hZ, Nat.card_zpowers, Subgroup.orderOf_mk]
    exact ht

theorem localStructure_of_solomon2AnInput
    (h : ComponentClassification.GSThmB.Solomon2AnInput) : Solomon75LocalStructure := by
  intro G _ _ _ z hz L n hn hLC hLpc hzL hperf hcard hquot
  have hcov : ∃ m : ℕ, 8 ≤ m ∧ m ≤ 11 ∧ IsDoubleCoverOfAlt ↥(centralizer ({z} : Set G)) m := by
    rcases h G z hz L n hn hLC hLpc hzL hperf hcard hquot with he | he
    · obtain ⟨h1, h2, h3⟩ :=
        CFSG.Sporadic.Recognition.McLCentralizer.mcl_involution_centralizer_alt8_of_certificate
          he hz
      exact ⟨8, le_rfl, by norm_num, isDoubleCoverOfAlt_of_cover hz (by norm_num) h1 h2 h3⟩
    · obtain ⟨h1, h2, h3⟩ :=
        CFSG.Sporadic.LySchreier.involution_centralizers_quasisimple he z hz
      exact ⟨11, by norm_num, le_rfl, ⟨h1, h2, h3⟩⟩
  obtain ⟨m, hm8, hm11, hcm⟩ := hcov
  refine ⟨m, hm8, hm11, ?_⟩
  have hbot := pPrimeCore_eq_bot_of_doubleCover hcm
  let e : ↥(centralizer ({z} : Set G)) ⧸ pPrimeCore 2 ↥(centralizer ({z} : Set G)) ≃*
      ↥(centralizer ({z} : Set G)) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact IVK.Lifted32.Hyp.isDoubleCoverOfAlt_of_equiv e.symm hcm

end CFSG.OddStandard.Solomon75
