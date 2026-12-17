module

public import CFSG.Open.LocalVocabulary
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.ClassicalGroups.PCoreSection
open CFSG.Open
variable {G : Type*} [Group G]

public theorem conj_mem_pCoreOf {p : ℕ} {X : Subgroup G} {g o : G} (hg : g ∈ X)
    (ho : o ∈ pCoreOf p X) : g * o * g⁻¹ ∈ pCoreOf p X := by
  unfold pCoreOf at ho ⊢
  obtain ⟨o', ho', rfl⟩ := ho
  exact ⟨⟨g, hg⟩ * o' * ⟨g, hg⟩⁻¹, CFSG.pCore_normal.conj_mem o' ho' _, rfl⟩

end CFSG.ClassicalGroups.PCoreSection

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {G : Type*} [Group G]

public theorem s6_pCoreOf_conj {P : Subgroup G} {g f : G} (hg : g ∈ P) (hf : f ∈ Open.pCoreOf 2 P) :
    g * f * g⁻¹ ∈ Open.pCoreOf 2 P := by
  rw [Quasithin.S153M.pCoreTwo_pCoreOf_eq] at hf ⊢
  obtain ⟨f', hf', rfl⟩ := hf
  have : (CFSG.pCore 2 ↥P).Normal := CFSG.pCore_normal
  exact ⟨⟨g, hg⟩ * f' * ⟨g, hg⟩⁻¹, this.conj_mem _ hf' _, rfl⟩

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.N3
open CFSG.Open
open Subgroup
variable {Γ : Type} [Group Γ] [Finite Γ] (X : Subgroup Γ)

public theorem pCoreOf_two_isPGroup : IsPGroup 2 (pCoreOf 2 X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp (CFSG.pCore_isPGroup (p := 2) (G := ↥X))
  refine IsPGroup.of_card (n := n) ?_
  unfold pCoreOf
  rw [Subgroup.card_map_of_injective X.subtype_injective, hn]

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.N3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem mem_pCoreOf_conj {G : Type} [Group G] {H : Subgroup G} {g y : G}
    (hgn : g ∈ Subgroup.normalizer H) (hy : y ∈ CFSG.Open.pCoreOf 2 H) :
    g * y * g⁻¹ ∈ CFSG.Open.pCoreOf 2 H := by
  obtain ⟨m, hm, hmval⟩ :=
    Subgroup.mem_map.mp (show y ∈ (CFSG.pCore 2 ↥H).map H.subtype from hy)
  have hmap : H.map (MulAut.conj g).toMonoidHom = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hgn
  let f : ↥H ≃* ↥H :=
    (MulEquiv.subgroupMap (MulAut.conj g) H).trans (MulEquiv.subgroupCongr hmap)
  have hfm : f m ∈ CFSG.pCore 2 ↥H := by
    rw [← CFSG.pCore_map_iso 2 f]
    exact Subgroup.mem_map_of_mem f.toMonoidHom hm
  refine Subgroup.mem_map.mpr ⟨f m, hfm, ?_⟩
  have hfval : (f m : G) = g * (m : G) * g⁻¹ := by
    show ((MulEquiv.subgroupMap (MulAut.conj g) H) m : G) = g * (m : G) * g⁻¹
    rw [MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply]
  show (f m : G) = g * y * g⁻¹
  rw [hfval, ← hmval]
  rfl

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.Quasithin.H13.K1262Two
open CFSG.Open
open Subgroup
variable {X : Type} [Group X]

public theorem _root_.CFSG.AGLEmbeddingD2.le_normalizer_twoCore (Y : Subgroup X) :
    Y ≤ Subgroup.normalizer (pCoreOf 2 Y : Set X) := by
  have key : ∀ g ∈ Y, ∀ u : X, u ∈ pCoreOf 2 Y → g * u * g⁻¹ ∈ pCoreOf 2 Y := by
    intro g hg u hu
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hu
    refine Subgroup.mem_map.mpr ⟨(⟨g, hg⟩ : ↥Y) * v * (⟨g, hg⟩ : ↥Y)⁻¹, ?_, ?_⟩
    · exact (CFSG.pCore_normal (p := 2) (G := ↥Y)).conj_mem v hv _
    · simp
  intro y hy
  rw [Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · intro hu
    exact key y hy u hu
  · intro hu
    have h := key y⁻¹ (Y.inv_mem hy) _ hu
    simpa [mul_assoc] using h

end CFSG.Quasithin.H13.K1262Two
