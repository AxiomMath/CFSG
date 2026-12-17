module

public import CFSG.LocalAnalysis.ComponentInitial.CertSmallLinear
public import CFSG.Adapters.LinearSmallCatalog
public import CFSG.Adapters.LinearFieldTransport
public import CFSG.Blueprint.Catalog
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.BinaryThreeSpaceFixedCodimensions
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card_2

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Matrix CFSG.Assembly.LowTwoRank CFSG.ClassicalModels

theorem PSL2_four_alternating_five_model (X : Type) [Group X]
    (hX : CFSG.Blueprint.LieModel X .PSL 2 2 2) : Nonempty (X ≃* alternatingGroup (Fin 5)) := by
  rcases hX with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hc
    obtain ⟨e5⟩ := nonempty_statedLinearModel_equiv_alternating_five K
      (Or.inl (by rw [hK]; norm_num))
    exact ⟨e.trans e5⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

theorem bijective_of_card_range {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hA : Nat.card f.range = Nat.card A) (hB : Nat.card f.range = Nat.card B) :
    Function.Bijective f := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hA] at h1
    refine Subgroup.eq_bot_of_card_eq _ ?_
    have hpos : 0 < Nat.card A := Nat.card_pos
    nlinarith
  · rw [← MonoidHom.range_eq_top]
    exact Subgroup.eq_top_of_card_eq _ hB

theorem card_PSL_two_zmod_seven :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hSL : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 7)) = 336 := by
    rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
    norm_num
  have hZ : Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 7))) = 2 := by
    rw [← SetLike.coe_sort_coe, (small_linear_paired_generator_certificate).1, Nat.card_eq_card_toFinset]
    decide
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 7)))
  rw [hSL, hZ] at h
  change Nat.card (SpecialLinearGroup (Fin 2) (ZMod 7) ⧸
    Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 7))) = 168
  omega

theorem nonempty_GL_three_two_equiv_PSL_two_seven :
    Nonempty (GL (Fin 3) (ZMod 2) ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  obtain ⟨-, hP, hfst, hsnd, -⟩ := small_linear_paired_generator_certificate
  set P := Subgroup.closure {smallLinearGenA, smallLinearGenB} with hPdef
  set f := (MonoidHom.fst (GL (Fin 3) (ZMod 2)) (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))).comp
    P.subtype with hf
  set g := (MonoidHom.snd (GL (Fin 3) (ZMod 2)) (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))).comp
    P.subtype with hg
  have hfr : f.range = P.map (MonoidHom.fst _ _) := by rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
  have hgr : g.range = P.map (MonoidHom.snd _ _) := by rw [hg, MonoidHom.range_comp, Subgroup.range_subtype]
  have hfb : Function.Bijective f := bijective_of_card_range f (by rw [hfr, hfst, hP])
    (by rw [hfr, hfst, card_gl32])
  have hgb : Function.Bijective g := bijective_of_card_range g (by rw [hgr, hsnd, hP])
    (by rw [hgr, hsnd, card_PSL_two_zmod_seven])
  exact ⟨(MulEquiv.ofBijective f hfb).symm.trans (MulEquiv.ofBijective g hgb)⟩

theorem PSL3_two_PSL2_seven_paired_isomorphism (X : Type) [Group X]
    (hX : CFSG.Blueprint.LieModel X .PSL 3 2 1) : CFSG.Blueprint.LieModel X .PSL 2 7 1 := by
  have h7 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rcases hX with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hc
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = Fintype.card (ZMod 2) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hK, pow_one]
    let φ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq hcard
    let e₁ : StatedProj (StatedSL 3 K) ≃* ProjectiveSpecialLinearGroup (Fin 3) (ZMod 2) :=
      (projectiveSpecialLinearGroupEquivStatedProj 3 K).symm.trans
        (projectiveSpecialLinearFieldEquiv φ (Fin 3))
    let e₂ : ProjectiveSpecialLinearGroup (Fin 3) (ZMod 2) ≃* SpecialLinearGroup (Fin 3) (ZMod 2) :=
      (QuotientGroup.quotientMulEquivOfEq center_SL_three_zmod_two_eq_bot).trans
        QuotientGroup.quotientBot
    let e₃ : SpecialLinearGroup (Fin 3) (ZMod 2) ≃* GL (Fin 3) (ZMod 2) :=
      MulEquiv.ofBijective _ bijective_toGL_three_zmod_two
    obtain ⟨e₄⟩ := nonempty_GL_three_two_equiv_PSL_two_seven
    have e₅ : ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) ≃* StatedProj (StatedSL 2 (ZMod 7)) :=
      projectiveSpecialLinearGroupEquivStatedProj 2 (ZMod 7)
    have hadm : StatedLieAdmissible .PSL 2 7 1 :=
      ⟨Nat.prime_seven, le_rfl, le_rfl, by decide, by decide⟩
    have hmem : (StatedLieTag.PSL) ∈ CFSG.Blueprint.classicalTags := by decide
    exact Or.inl ⟨hmem, hadm, ZMod 7, inferInstance, inferInstance,
      by rw [Nat.card_zmod, pow_one], ⟨((((e.trans e₁).trans e₂).trans e₃).trans e₄).trans e₅⟩⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.Open.StatedAPI

public theorem statedClassicalModel_psl_two_seven_of_psl_three_two {X : Type} [Group X]
    (h : StatedClassicalModel X .PSL 3 2 1) : StatedClassicalModel X .PSL 2 7 1 := by
  have hL : CFSG.Blueprint.LieModel X .PSL 3 2 1 := Or.inl ⟨by decide, h⟩
  have h7 := CFSG.LocalAnalysis.ComponentInitial.PSL3_two_PSL2_seven_paired_isomorphism X hL
  rcases h7 with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · exact hc
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end CFSG.Open.StatedAPI

namespace CFSG.OddStandard.Seitz77
open Subgroup
open CFSG
open CFSG.Blueprint

public theorem lieModel_of_alt {Y : Type} [Group Y]
    (e : Y ≃* alternatingGroup (Fin 5)) : LieModel Y .PSL 2 2 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
  obtain ⟨e5⟩ := CFSG.ClassicalModels.nonempty_statedLinearModel_equiv_alternating_five
    (GaloisField 2 2) (Or.inl (by rw [hK]; norm_num))
  exact Or.inl ⟨by decide, ⟨Nat.prime_two, by norm_num, by decide⟩, GaloisField 2 2,
    inferInstance, inferInstance, hK, ⟨e.trans e5.symm⟩⟩

end CFSG.OddStandard.Seitz77

namespace CFSG.LocalAnalysis.ComponentInitial.SteinbergCE
open Subgroup
open Matrix
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial

public theorem statedClassicalModel_PSL_two_seven_of_GL_three_two {J : Type} [Group J]
    (e : J ≃* GL (Fin 3) (ZMod 2)) : StatedClassicalModel (J ⧸ center J) .PSL 2 7 1 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hZ : center J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 : e x ∈ center (GL (Fin 3) (ZMod 2)) := by
      rw [mem_center_iff]
      intro y
      obtain ⟨y', rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, (mem_center_iff.mp hx) y']
    rw [center_GL_three_zmod_two_eq_bot, mem_bot] at h1
    rw [mem_bot, ← map_eq_one_iff e e.injective, h1]
  obtain ⟨e₇⟩ := nonempty_GL_three_two_equiv_PSL_two_seven
  refine ⟨⟨Nat.prime_seven, le_rfl, le_rfl, by decide, by decide⟩, ZMod 7, inferInstance,
    inferInstance, by rw [Nat.card_zmod, pow_one], ⟨?_⟩⟩
  exact ((((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).trans e).trans
    e₇).trans (projectiveSpecialLinearGroupEquivStatedProj 2 (ZMod 7))

end CFSG.LocalAnalysis.ComponentInitial.SteinbergCE
