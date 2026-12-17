module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData.CentreNineLie
public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.OrdinaryProofs.AlternatingNineFree
public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.OrdinaryProofs.CentreNineFree
public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.OrdinaryProofs.AtlasOrders
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.Adapters.LinearCatalogStated

public section

namespace CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs

open CFSG.Open CFSG.AGLEmbedding CFSG.Blueprint.Multiplier
  CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

theorem not_nine_dvd_multiplier_of_A_one_seven (hG : GriessAllModelsStatement) {Y : Type}
    [Group Y] (d1 : TauCeti.LieTypeIndex) (hv : d1.Valid) (q : TauCeti.PrimePower)
    (hd : d1 = .A 1 q) (hq : q.card = 7)
    (e : Y ≃* (TauCeti.CFSGIndex.lie ⟨d1, hv⟩).Group) :
    ¬ 9 ∣ Nat.card (griessHopfMultiplier Y) := by
  subst hd
  obtain ⟨hp, hqe⟩ := primePower_card_seven hq
  have h := HardMathSupport.Cooperstein.Coordinator.statedClassicalModel_PSL_of_lieA hv e
  rw [hp, hqe] at h
  rw [WeakBlockModuleData.card_multiplier_eq hG (t := .PSL) (n := 1 + 1) (p := 7) (f := 1)
    ⟨h.1, Or.inl h⟩]
  norm_num [genericOrders, exceptionalOrders]

theorem not_nine_dvd_multiplier_of_twistedA_two_three (hG : GriessAllModelsStatement) {Y : Type}
    [Group Y] (d1 : TauCeti.LieTypeIndex) (hv : d1.Valid) (q : TauCeti.PrimePower)
    (hd : d1 = .twistedA 2 q) (hq : q.card = 3)
    (e : Y ≃* (TauCeti.CFSGIndex.lie ⟨d1, hv⟩).Group) :
    ¬ 9 ∣ Nat.card (griessHopfMultiplier Y) := by
  subst hd
  obtain ⟨hp, hqe⟩ := primePower_eq_three hq
  have h := CFSG.QuasithinUnique.SQTK.statedClassicalModel_twistedA 2 q hv e
  rw [hp, hqe] at h
  rw [WeakBlockModuleData.card_multiplier_eq hG (t := .PSU) (n := 2 + 1) (p := 3) (f := 1)
    ⟨h.1, Or.inl h⟩]
  norm_num [genericOrders, exceptionalOrders]

theorem not_nine_dvd_griess_of_small_nineThreeTwo
    (hG : GriessAllModelsStatement) {S : Type} [Group S]
    (h : (∃ d : TauCeti.ValidLieTypeIndex, IsClassicalOrG2IndexTwo d.1 ∧
        Nonempty (S ≃* (TauCeti.CFSGIndex.lie d).Group)) ∨
      (∃ n : ℕ, (n = 5 ∨ n = 6 ∨ n = 8) ∧ Nonempty (S ≃* alternatingGroup (Fin n))) ∨
      (∃ d : TauCeti.ValidLieTypeIndex, (∃ q : TauCeti.PrimePower, q.card = 7 ∧ d.1 = .A 1 q) ∧
        Nonempty (S ≃* (TauCeti.CFSGIndex.lie d).Group)) ∨
      (∃ d : TauCeti.ValidLieTypeIndex, (∃ q : TauCeti.PrimePower, q.card = 3 ∧
        d.1 = .twistedA 2 q) ∧ Nonempty (S ≃* (TauCeti.CFSGIndex.lie d).Group))) :
    ¬ 9 ∣ Nat.card (griessHopfMultiplier S) := by
  rcases h with ⟨d, hd, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨d, ⟨q, hq, hdq⟩, ⟨e⟩⟩ | ⟨d, ⟨q, hq, hdq⟩, ⟨e⟩⟩
  · exact not_nine_dvd_multiplier_of_classicalIndexTwo hG d hd e
  · have hm : 5 ≤ n := by omega
    exact not_nine_dvd_card_griessHopfMultiplier_of_mulEquiv_alternating hm e
  · obtain ⟨d1, hv⟩ := d
    simp only at hdq
    exact not_nine_dvd_multiplier_of_A_one_seven hG d1 hv q hdq hq e
  · obtain ⟨d1, hv⟩ := d
    simp only at hdq
    exact not_nine_dvd_multiplier_of_twistedA_two_three hG d1 hv q hdq hq e

theorem not_nine_dvd_barM_inf_centralizer_of_small_nineThreeTwo
    (hG : GriessAllModelsStatement) {G : Type} [Group G] [Finite G] (M L : Subgroup G)
    (hperf : Group.IsPerfect ↥(barM M L))
    (h : (∃ d : TauCeti.ValidLieTypeIndex, IsClassicalOrG2IndexTwo d.1 ∧
        Nonempty ((↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ≃*
          (TauCeti.CFSGIndex.lie d).Group)) ∨
      (∃ n : ℕ, (n = 5 ∨ n = 6 ∨ n = 8) ∧
        Nonempty ((↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ≃* alternatingGroup (Fin n))) ∨
      (∃ d : TauCeti.ValidLieTypeIndex, (∃ q : TauCeti.PrimePower, q.card = 7 ∧ d.1 = .A 1 q) ∧
        Nonempty ((↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ≃*
          (TauCeti.CFSGIndex.lie d).Group)) ∨
      (∃ d : TauCeti.ValidLieTypeIndex, (∃ q : TauCeti.PrimePower, q.card = 3 ∧
        d.1 = .twistedA 2 q) ∧
        Nonempty ((↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ≃*
          (TauCeti.CFSGIndex.lie d).Group))) :
    ¬ 9 ∣ Nat.card (barM M L ⊓
      Subgroup.centralizer (barM M L : Set (↥M ⧸ CFSG.pCore 2 ↥M)) : Subgroup _) := by
  rw [LocalAnalysis.UniquenessCase.PartOne.Section8.r873shp_card_inf_centralizer (barM M L)]
  exact not_nine_dvd_card_center_of_griess hperf (MulEquiv.refl _)
    (not_nine_dvd_griess_of_small_nineThreeTwo hG h)

end CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs
