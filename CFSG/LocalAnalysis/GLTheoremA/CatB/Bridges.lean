module

public import CFSG.LocalAnalysis.GLTheoremA.S9.Defs
public import CFSG.LocalAnalysis.GLTheoremA.S4.FullCover.MultLie
public import CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Model
public import CFSG.Sporadic.Co2Smith.Defs
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanChevInnerOmega
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
public import CFSG.Models.Blueprint
public import CFSG.Blueprint.SourceClassicalTransportOrthogonal
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.GLTheoremA.CatB

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 TauCeti

theorem lieIndex_isSp6two {S : Type} [Group S] (h : catalogIs S S9.isSp6two) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid), q.card = 2 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.B 3 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | B r q =>
    rcases r with _ | _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

theorem lieIndex_isU4two {S : Type} [Group S] (h : catalogIs S S9.isU4two) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid), q.card = 2 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.twistedA 3 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

theorem lieIndex_isU5two {S : Type} [Group S] (h : catalogIs S S9.isU5two) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.twistedA 4 q).Valid), q.card = 2 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.twistedA 4 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

theorem lieIndex_isU3eight {S : Type} [Group S] (h : catalogIs S S9.isU3eight) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.twistedA 2 q).Valid), q.card = 8 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.twistedA 2 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

theorem lieIndex_isD4two {S : Type} [Group S] (h : catalogIs S S9.isD4two) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid), q.card = 2 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.D 4 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | D r q =>
    rcases r with _ | _ | _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

@[expose] noncomputable def statedProjZMod2Equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (GL ι (ZMod 2))) : StatedProj H ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq (by
      rw [CFSG.Open.StatedAPI.statedScalars_zmod_two_eq_bot, Subgroup.bot_subgroupOf])).trans
    QuotientGroup.quotientBot

@[expose] noncomputable def statedProjEquivZMod2 {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (φ : K ≃+* ZMod 2) {H : Subgroup (GL ι K)} {H' : Subgroup (GL ι (ZMod 2))}
    (hH : H.map (CFSG.Adapters.RankTwoModelTransports.glCongr (ι := ι) φ).toMonoidHom = H') :
    StatedProj H ≃* H' :=
  (CFSG.Adapters.RankTwoModelTransports.statedProjCongr
    (CFSG.Adapters.RankTwoModelTransports.glCongr (ι := ι) φ) hH
    (CFSG.Adapters.RankTwoModelTransports.glCongr_statedScalars φ)).trans
    (statedProjZMod2Equiv H')

theorem bridge_sp6two {S : Type} [Group S] (h : catalogIs S S9.isSp6two) :
    Nonempty (S ≃* CFSG.Sporadic.Co2Smith.Sp62) := by
  obtain ⟨q, hv, hq, ⟨e⟩⟩ := lieIndex_isSp6two h
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 1) (by norm_num)
    (hq.trans (by norm_num))
  rcases CFSG.Models.lieModel_B 3 q hv e with hm | hm
  · rw [h1, h2] at hm
    obtain ⟨-, K, _, _, hK, ⟨e'⟩⟩ := hm.statedClassicalModel (by decide)
    obtain ⟨φ⟩ := exists_ringEquiv_zmod_two (F := K) (by rw [hK]; norm_num)
    exact ⟨e'.trans (statedProjEquivZMod2 φ
      (CFSG.Adapters.RankTwoModelTransports.glCongr_statedSp φ 3))⟩
  · rw [h1, h2] at hm
    exact absurd hm.admissible.2.2.2 (by norm_num)

theorem bridge_u4two {S : Type} [Group S] (h : catalogIs S S9.isU4two) :
    Nonempty (S ≃* CFSG.GH74.Exceptional.PSp43) := by
  obtain ⟨q, hv, hq, ⟨e⟩⟩ := lieIndex_isU4two h
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 1) (by norm_num)
    (hq.trans (by norm_num))
  have hm := lieModel_twistedA_pp 3 q hv e
  rw [h1, h2] at hm
  obtain ⟨-, K, _, _, hK, ⟨e'⟩⟩ := hm.statedClassicalModel (by decide)
  have : Fintype K := Fintype.ofFinite K
  have : Fintype CFSG.Blueprint.Fischer.K := Fintype.ofFinite _
  have hc : Fintype.card K = Fintype.card CFSG.Blueprint.Fischer.K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
      CFSG.Fischer.Classification.Unitary.card_K]
  exact ⟨(e'.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv
    (FiniteField.ringEquivOfCardEq hc) 4 (2 ^ 1))).trans
    (CFSG.GH74.Exceptional.u2FourEquiv.symm.trans
      CFSG.GH74.Exceptional.psp43EquivU2.symm)⟩

theorem bridge_u5two {S : Type} [Group S] (h : catalogIs S S9.isU5two) :
    Nonempty (S ≃* CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.SU52) := by
  obtain ⟨q, hv, hq, ⟨e⟩⟩ := lieIndex_isU5two h
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 1) (by norm_num)
    (hq.trans (by norm_num))
  have hm := lieModel_twistedA_pp 4 q hv e
  rw [h1, h2] at hm
  exact CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.modelEquiv (hm.toBlueprint (by decide))

theorem bridge_u3eight {S : Type} [Group S] (h : catalogIs S S9.isU3eight) :
    Nonempty (S ≃* StatedProj (StatedSU 3 (2 ^ 3) (GaloisField 2 6))) := by
  obtain ⟨q, hv, hq, ⟨e⟩⟩ := lieIndex_isU3eight h
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 3) (by norm_num)
    (hq.trans (by norm_num))
  have hm := lieModel_twistedA_pp 2 q hv e
  rw [h1, h2] at hm
  obtain ⟨-, K, _, _, hK, ⟨e'⟩⟩ := hm.statedClassicalModel (by decide)
  have : Fintype K := Fintype.ofFinite K
  have : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have hc : Fintype.card K = Fintype.card (GaloisField 2 6) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK, GaloisField.card 2 6 (by norm_num)]
    norm_num
  exact ⟨e'.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv
    (FiniteField.ringEquivOfCardEq hc) 3 (2 ^ 3))⟩

section Omega

open Matrix CFSG.Adapters.RankTwoModelTransports CFSG.Blueprint.EvenSource

variable {K L : Type} [Field K] [Field L]

theorem map_matrixOrthogonal_plus (φ : K ≃+* L) (n : ℕ) :
    (matrixOrthogonal (StatedQuadPlus n K)).map
        (glCongr (ι := Fin n ⊕ Fin n) φ).toMonoidHom =
      matrixOrthogonal (StatedQuadPlus n L) := by
  ext B
  rw [Subgroup.mem_map_equiv]
  change (∀ v, StatedQuadPlus n K ((((glCongr (ι := Fin n ⊕ Fin n) φ).symm B : GL _ K) :
      Matrix _ _ K) *ᵥ v) = StatedQuadPlus n K v) ↔
    ∀ w, StatedQuadPlus n L ((B : Matrix _ _ L) *ᵥ w) = StatedQuadPlus n L w
  rw [glCongr_symm_coe]
  have hmul : ∀ v : Fin n ⊕ Fin n → K,
      (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L) *ᵥ (φ ∘ v) =
        φ ∘ (((B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L).map φ.symm) *ᵥ v) := by
    intro v
    funext i
    have := RingHom.map_mulVec φ.toRingHom ((B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L).map φ.symm)
      v i
    rw [Matrix.map_map] at this
    have hid : (⇑φ.toRingHom ∘ ⇑φ.symm) = id := by funext x; simp
    rw [hid, Matrix.map_id] at this
    simpa using this.symm
  constructor
  · intro H w
    have := H (φ.symm ∘ w)
    have hw : φ ∘ (φ.symm ∘ w) = w := by funext x; simp
    have h1 := hmul (φ.symm ∘ w)
    rw [hw] at h1
    rw [h1, Blueprint.EvenSource.statedQuadPlus_map, this, ← Blueprint.EvenSource.statedQuadPlus_map, hw]
  · intro H v
    have := H (φ ∘ v)
    rw [hmul v, Blueprint.EvenSource.statedQuadPlus_map, Blueprint.EvenSource.statedQuadPlus_map] at this
    exact φ.injective this

theorem glCongr_statedOmega_plus (φ : K ≃+* L) (n : ℕ) :
    (StatedOmega (StatedQuadPlus n K)).map (glCongr (ι := Fin n ⊕ Fin n) φ).toMonoidHom =
      StatedOmega (StatedQuadPlus n L) := by
  rw [statedOmega_eq_commutator, statedOmega_eq_commutator, Subgroup.map_commutator,
    map_matrixOrthogonal_plus]

end Omega

theorem bridge_d4two {S : Type} [Group S] (h : catalogIs S S9.isD4two) :
    Nonempty (S ≃* CFSG.AGLEmbedding.Om8) := by
  obtain ⟨q, hv, hq, ⟨e⟩⟩ := lieIndex_isD4two h
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 1) (by norm_num)
    (hq.trans (by norm_num))
  have hm := CFSG.Models.lieModel_D 4 q hv e
  rw [h1, h2] at hm
  obtain ⟨-, K, _, _, hK, ⟨e'⟩⟩ := hm.statedClassicalModel (by decide)
  obtain ⟨φ⟩ := exists_ringEquiv_zmod_two (F := K) (by rw [hK]; norm_num)
  exact ⟨e'.trans (statedProjEquivZMod2 φ (glCongr_statedOmega_plus φ 4))⟩

def pp2 : PrimePower := ⟨2, 1, Nat.prime_two, Nat.one_pos⟩

theorem valid_twistedA_three : (LieTypeIndex.twistedA 3 pp2).Valid := by
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff]
  simp [pp2]

theorem catalogIs_u4two_of_statedProj {X : Type} [Group X] {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) (e : X ≃* StatedProj (StatedSU 4 (2 ^ 1) K)) :
    catalogIs X S9.isU4two := by
  have hc2 : ValidLieTypeIndex.characteristic ⟨.twistedA 3 pp2, valid_twistedA_three⟩ = 2 :=
    LieTypeIndex.characteristic_twistedA 3 pp2
  have hf2 : ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 pp2, valid_twistedA_three⟩ = 1 :=
    LieTypeIndex.fieldExponent_twistedA 3 pp2
  have eq := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 3 pp2 valid_twistedA_three
  have hq : ValidLieTypeIndex.characteristic ⟨.twistedA 3 pp2, valid_twistedA_three⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 pp2, valid_twistedA_three⟩ = 2 ^ 1 := by
    rw [hc2, hf2]
  rw [← hq] at e
  have : Fintype K := Fintype.ofFinite K
  have : Fintype (GaloisField (ValidLieTypeIndex.characteristic
    ⟨.twistedA 3 pp2, valid_twistedA_three⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 pp2, valid_twistedA_three⟩)) :=
    Fintype.ofFinite _
  have hc : Fintype.card K = Fintype.card (GaloisField (ValidLieTypeIndex.characteristic
      ⟨.twistedA 3 pp2, valid_twistedA_three⟩)
        (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 pp2, valid_twistedA_three⟩)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
      GaloisField.card _ _ (by rw [hf2]; norm_num), hc2, hf2]
    norm_num
  refine ⟨.lie ⟨.twistedA 3 pp2, valid_twistedA_three⟩, ?_, ⟨?_⟩⟩
  · show pp2.card = 2
    rw [PrimePower.card_def]
    norm_num [pp2]
  · exact (e.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv
      (FiniteField.ringEquivOfCardEq hc) 4 _)).trans eq.symm


end CFSG.LocalAnalysis.GLTheoremA.CatB

end

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.U48
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.LocalAnalysis.GLTheoremA.CatB

public theorem card_of_isU4two {S : Type} [Group S] (h : catalogIs S S9.isU4two) : Nat.card S = 25920 := by
  obtain ⟨g⟩ := bridge_u4two h
  rw [Nat.card_congr g.toEquiv]
  exact CFSG.LieType.Multipliers.U42.card_PSp43

end CFSG.LocalAnalysis.GLTheoremA.CatB.U48

namespace CFSG.LocalAnalysis.GLTheoremA.S265A
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA
variable {Ω : Type} [Group Ω] [Finite Ω] {K : Subgroup Ω}

omit [Finite Ω] in
public theorem three_dvd_card_of_sp6 (hJ : catalogIs (PSimple 3 K) S9.isSp6two) :
    3 ∣ Nat.card ↥K := by
  obtain ⟨e⟩ := CatB.bridge_sp6two hJ
  have hc : Nat.card (StatedSp 3 (ZMod 2)) = 1451520 := by
    rw [CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.card_statedSp, Nat.card_zmod,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert (by norm_num),
      Finset.prod_pair (by norm_num)]
    norm_num
  have h3 : 3 ∣ Nat.card (PSimple 3 K) := by
    rw [(Nat.card_congr e.toEquiv).trans hc]
    norm_num
  exact h3.trans ((Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_quotient_dvd_card _))

end CFSG.LocalAnalysis.GLTheoremA.S265A

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Yardstones.Md0ec50421ce4

public theorem i1416_chev3_of_u42 {S : Type} [Group S] (h : catalogIs S S9.isU4two) : IsChevSimple 3 S := by
  obtain ⟨q, hv, hq2, ⟨e⟩⟩ := CFSG.LocalAnalysis.GLTheoremA.CatB.lieIndex_isU4two h
  exact Or.inr ⟨.lie ⟨.twistedA 3 q, hv⟩, ⟨hq2, rfl⟩, ⟨e⟩⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Yardstones.Md0ec50421ce4
open TauCeti
open CFSG.LocalAnalysis.GLTheoremA.CatB

public theorem lieIndex_u6two {S : Type} [Group S] (h : catalogIs S S9.isU6two) :
    ∃ (q : PrimePower) (hv : (LieTypeIndex.twistedA 5 q).Valid), q.card = 2 ∧
      Nonempty (S ≃* ValidLieTypeIndex.Group ⟨.twistedA 5 q, hv⟩) := by
  obtain ⟨d, hv, hP, ⟨e⟩⟩ := exists_lieIndex h
  cases d with
  | twistedA r q =>
    rcases r with _ | _ | _ | _ | _ | _ | r
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact hP.elim
    · exact ⟨q, hv, hP, ⟨e⟩⟩
    · exact hP.elim
  | _ => exact hP.elim

end CFSG.LocalAnalysis.GLTheoremA
