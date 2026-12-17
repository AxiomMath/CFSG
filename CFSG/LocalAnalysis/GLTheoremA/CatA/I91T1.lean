module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.FRRes168
public import CFSG.LocalAnalysis.GLTheoremA.CatA.FRResTwF4
public import CFSG.LocalAnalysis.GLTheoremA.CatA.FRResTD4
public import CFSG.LocalAnalysis.GLTheoremA.S10.YS09Cat11
public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4XAsm2
public import CFSG.Adapters.ClassicalCatalogLinearUnitary
public import CFSG.LocalAnalysis.SeitzReduction.UnitaryPilotCatTypeDet
public import CFSG.LocalAnalysis.SeitzReduction.CrossCharCert
public import CFSG.LocalAnalysis.GLTheoremA.CatB.Bridges
public import CFSG.LocalAnalysis.GLTheoremA.S10.InputsBeta
public import CFSG.LocalAnalysis.GLTheoremA.S4.FullCover.MultLie
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Index
public import CFSG.LieType.Multipliers.U62Sylow
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanChevOuterD42Spec
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreEven
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreL34
public import CFSG.LocalAnalysis.ComponentClassification.Foote5CoreRes
public import CFSG.Quasithin.Recognition.CertTrialityCheckInputs
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SmallTwoIVDefs

public section

namespace CFSG.LocalAnalysis.GLTheoremA

namespace I91T

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.StandardType CFSG.Assembly TauCeti
open CFSG.LocalAnalysis.GLTheoremA.S10 CFSG.LocalAnalysis.GLTheoremA.CatB
open CFSG.Adapters.RankTwoModelTransports

theorem psu6_index {R : Type} [Group R] {p f : ℕ} (hadm : StatedLieAdmissible .PSU 6 p f)
    (h : StatedClassicalModel R .PSU 6 p f) :
    ∃ hv : (LieTypeIndex.twistedA 5 ⟨p, f, hadm.1, by have hf := hadm.2.1; omega⟩).Valid,
      Nonempty (R ≃* (CFSGIndex.lie ⟨_, hv⟩).Group) := by
  obtain ⟨hadm', K, hfield, hfinite, hK, ⟨e⟩⟩ := h
  let _ := hfield
  let _ := hfinite
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  have hv := CFSG.ClassicalModels.unitaryCatalog_index_valid 6 p f hadm
  let _ : Fact p.Prime := ⟨hp⟩
  let q : PrimePower := ⟨p, f, hp, by omega⟩
  let L := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card K = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
      GaloisField.card p (2 * f) (by omega), ← pow_mul, mul_comm]
  let φ : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  let e1 := statedProjCongr (glCongr (ι := Fin 6) φ) (glCongr_statedSU φ 6 (p ^ f))
    (glCongr_statedScalars φ)
  have hv' : (LieTypeIndex.twistedA 5 q).Valid := hv
  let eT := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 5 q hv'
  exact ⟨hv', ⟨(e.trans e1).trans eT.symm⟩⟩

theorem catalogIs_isU6n_of_lieModel {R : Type} [Group R] {m : ℕ} (_hm : 1 ≤ m)
    (h : CFSG.Blueprint.LieModel R .PSU 6 2 m) : catalogIs R (isU6n m) := by
  rcases h with ⟨-, hS⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
  · obtain ⟨hv, ⟨e⟩⟩ := psu6_index hS.1 hS
    exact ⟨.lie ⟨_, hv⟩, ⟨rfl, rfl⟩, ⟨e⟩⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

theorem lieModel_of_catalogIs_isU6n {R : Type} [Group R] {m : ℕ}
    (hcat : catalogIs R (isU6n m)) : CFSG.Blueprint.LieModel R .PSU 6 2 m := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex hcat
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | _ | _ | _ | r
    all_goals try exact hP.elim
    · have hm := lieModel_twistedA_pp 5 q hv e
      rw [hP.1, hP.2] at hm
      exact CFSG.Models.LieModel.toBlueprint (by decide) hm
  | _ => exact hP.elim


section Certified


end Certified

end I91T

end CFSG.LocalAnalysis.GLTheoremA
