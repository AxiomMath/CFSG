module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1SigComm
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC34Ten
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeY2
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC165Model
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.R1613gCase153
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise IsMulCommutative

section Delta

variable {W : Type} [CommGroup W]

theorem s16e_core_deltaSym [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W} {p r : ℕ}
    (hp : p = 3 ∨ p = 7) (hr : 3 ≤ r) (hE : IsElemAbelianOfRank p r ↥L)
    (hWL : commSub ⊤ L = ⊤) (hW : Conc4_136W A t L) :
    ⁅L, Subgroup.zpowers t⁆ ≠ ⊥ ∧ ∃ m : ℕ, DeltaSym A t (⊤ : Subgroup W) r m := by
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hcomm := s16e_comm_of_elem hE
  have hcard : Nat.card ↥L = p ^ r := A38.card_eq_of_isElemAbelianOfRank hpp hE
  have hp3 : 3 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have h27 : 27 ≤ p ^ r :=
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
  obtain ⟨-, -, h⟩ := hW
  rcases h with h133 | ⟨K, hK, g, hg, hKne, hLK, htens⟩ | ⟨hcomp, -, -⟩ | ⟨-, -, hcomp, -⟩
  · obtain ⟨p', hp'p, -, hLt, -, halt⟩ := h133
    rcases halt with ⟨hcyc, h | h | h⟩ | ⟨hcyc, h⟩ | ⟨h1p2, h⟩ | ⟨hEA, h8, -⟩ |
      ⟨hcyc, h | h⟩ | ⟨r', m', hpm, hr2, hEAr, hrk', hDelta⟩ | ⟨hEA, h6, hinv⟩
    · exfalso; have := hcyc.2; omega
    · exfalso; have := hcyc.2; omega
    · exfalso; have := hcyc.2; omega
    · exfalso; have := hcyc.2; omega
    · exact (r1613g_not_isPOnePlusTwo_of_comm hcomm h1p2).elim
    · exfalso
      have hc9 : Nat.card ↥L = 9 := by
        have h9' := A38.card_eq_of_isElemAbelianOfRank (by norm_num : Nat.Prime 3) hEA
        simpa using h9'
      omega
    · exfalso; have := hcyc.2; omega
    · exfalso; have := hcyc.2; omega
    · have hp'pr : p'.Prime := hp'p
      have hcard' : Nat.card ↥L = p' ^ r' := A38.card_eq_of_isElemAbelianOfRank hp'pr hEAr
      have hpow : p ^ r = p' ^ r' := hcard.symm.trans hcard'
      obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + 1 := ⟨r - 1, by omega⟩
      obtain ⟨r₂, rfl⟩ : ∃ r₂, r' = r₂ + 1 := ⟨r' - 1, by omega⟩
      obtain ⟨hpp', hrr'⟩ := Nat.Prime.pow_inj hpp hp'pr hpow
      subst hpp'
      have hrr : r₁ = r₂ := hrr'
      subst hrr
      rw [hWL] at hDelta
      exact ⟨hLt, m', hDelta⟩
    · exfalso
      have hc9 : Nat.card ↥L = 9 := by
        have h9' := A38.card_eq_of_isElemAbelianOfRank (by norm_num : Nat.Prime 3) hEA
        simpa using h9'
      omega
  · exfalso
    have hKL : K ≤ L := hLK ▸ le_sup_left
    exact Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux.not_isQuasisimple_of_comm
      (fun a b => Subtype.ext (by
        have h := congrArg (fun x : ↥L => (x : MulAut W))
          (hcomm ⟨a.1, hKL a.2⟩ ⟨b.1, hKL b.2⟩)
        exact h)) hK.2.2
  · exact (Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux.not_isQuasisimple_of_comm hcomm hcomp.2.2).elim
  · exact (Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux.not_isQuasisimple_of_comm hcomm hcomp.2.2).elim

end Delta

variable {G : Type} [Group G] [Finite G]

theorem s16e_mem_sig_of_elem_core (D : Data G) (hSg : UC6S846.SigmaStd D) (h127 : R127 D)
    (h1110 : R1110Core D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hconc : Conc4_136 D V₀ V hV L)
    (hs : s15 D.M V₀ V hV L = 1) {p r : ℕ} (hp : p = 3 ∨ p = 7) (hr : 6 ≤ r)
    (hE : IsElemAbelianOfRank p r ↥(lBar V₀ V hV L)) : p ∈ D.sig := by
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hpp⟩
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> norm_num
  have hwT : wTil V₀ V hV L = ⊤ := wTil_eq_top_of_case163_2 hconc hs
  obtain ⟨t, htA, ht2, ht1, htrk, hW⟩ := id hconc
  obtain ⟨hLt, m, hD⟩ := s16e_core_deltaSym hp (by omega) hE hwT hW
  have hLA : lBar V₀ V hV L ≤ Mbar D.M V₀ V hV := barSub_mono V₀ V hV hset.hyp151.le
  have hLn : ∀ g ∈ Mbar D.M V₀ V hV,
      (lBar V₀ V hV L).map (MulAut.conj g).toMonoidHom = lBar V₀ V hV L :=
    fun g hg => lBar_conj_eq_of_s15_eq_one hs hg
  have hLcomm : lBar V₀ V hV L ≤ ⁅Mbar D.M V₀ V hV, Mbar D.M V₀ V hV⁆ :=
    s16e_comm_le_commutator hpp (by omega) hLA hLn hE hLt hD
  have hpf := hset.hyp16.hyp125.pairFacts
  have hMs : D.M ≤ stabTil V₀ V := le_stabTil hpf.le_normalizer hpf.le_normalizer₀
  have hNorm : ((F11.CTilde D.M V₀ V).subgroupOf D.M).Normal :=
    s15_Three_cTilde_normal hV hMs
  obtain ⟨Φ, -⟩ := s15_Three_barImage_equiv hV hMs
  let Xbar : Subgroup (F11.MBar11 D.M V₀ V) :=
    ((lBar V₀ V hV L).subgroupOf (Mbar D.M V₀ V hV)).map Φ.symm.toMonoidHom
  have hNsub : ((lBar V₀ V hV L).subgroupOf (Mbar D.M V₀ V hV)).Normal :=
    s16e_core_normal_subgroupOf hLn
  have hXnorm : Xbar.Normal := hNsub.map Φ.symm.toMonoidHom Φ.symm.surjective
  have hXcard : Nat.card Xbar = p ^ r := by
    rw [show Xbar = _ from rfl, Subgroup.card_map_of_injective Φ.symm.injective,
      card_subgroupOf_of_le hLA, A38.card_eq_of_isElemAbelianOfRank hpp hE]
  have hel : IsElemAbelian p (lBar V₀ V hV L) := s16e_core_isElemAbelian hE
  have hel' : IsElemAbelian p ((lBar V₀ V hV L).subgroupOf (Mbar D.M V₀ V hV)) :=
    s16e_core_isElemAbelian_comap hel (Mbar D.M V₀ V hV).subtype (Subgroup.subtype_injective _)
  have hXel : IsElemAbelian p Xbar := by
    rw [show Xbar = _ from rfl]
    exact s16e_core_isElemAbelian_map hel' Φ.symm
  have hmapc : (⁅(⊤ : Subgroup (F11.MBar11 D.M V₀ V)),
      (⊤ : Subgroup (F11.MBar11 D.M V₀ V))⁆).map Φ.toMonoidHom =
      ⁅(⊤ : Subgroup ↥(Mbar D.M V₀ V hV)), (⊤ : Subgroup ↥(Mbar D.M V₀ V hV))⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top]
    have hrange : Φ.toMonoidHom.range = (⊤ : Subgroup ↥(Mbar D.M V₀ V hV)) :=
      MonoidHom.range_eq_top.mpr Φ.surjective
    rw [hrange]
  have hXc : Xbar ≤ ⁅(⊤ : Subgroup (F11.MBar11 D.M V₀ V)),
      (⊤ : Subgroup (F11.MBar11 D.M V₀ V))⁆ := by
    have h1 : Xbar.map Φ.toMonoidHom ≤
        ⁅(⊤ : Subgroup ↥(Mbar D.M V₀ V hV)), (⊤ : Subgroup ↥(Mbar D.M V₀ V hV))⁆ := by
      rw [show Xbar = _ from rfl, Subgroup.map_map]
      have hcomp : Φ.toMonoidHom.comp Φ.symm.toMonoidHom = MonoidHom.id _ := by ext; simp
      rw [hcomp, Subgroup.map_id, ← s16e_core_subgroupOf_commutator_self (Mbar D.M V₀ V hV)]
      exact fun z hz => hLcomm (Subgroup.mem_subgroupOf.mp hz)
    intro x hx
    have hxmap : Φ x ∈ Xbar.map Φ.toMonoidHom := ⟨x, hx, rfl⟩
    have hxcomm : Φ x ∈ ⁅(⊤ : Subgroup ↥(Mbar D.M V₀ V hV)),
        (⊤ : Subgroup ↥(Mbar D.M V₀ V hV))⁆ := h1 hxmap
    rw [← hmapc] at hxcomm
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hxcomm
    rwa [Φ.injective hyx] at hy
  have hH11 : F11.Hyp11 D V₀ V := Hyp125.hyp11 h127 hset.hyp16.hyp125
  obtain ⟨P, hP⟩ := CFSG.ABGLocalTools.exists_isSylowOf p (F11.O2p p D.M)
  have hO2p_le : F11.O2p p D.M ≤ D.M := by
    rw [F11.O2p]
    exact Subgroup.map_subtype_le _
  have hPle : P ≤ D.M := by
    obtain ⟨Q, hQ⟩ := hP
    rw [← hQ]
    exact (Subgroup.map_subtype_le (Q : Subgroup ↥(F11.O2p p D.M))).trans hO2p_le
  have hBple : F11.barPreimage11 D.M V₀ V Xbar ≤ D.M := by
    rw [F11.barPreimage11]
    exact Subgroup.map_subtype_le _
  have hRle : P ⊓ ⁅D.M, D.M⁆ ⊓ F11.barPreimage11 D.M V₀ V Xbar ≤ D.M :=
    (inf_le_left.trans inf_le_left).trans hPle
  have hOmega : F11.Omega1p p (P ⊓ ⁅D.M, D.M⁆ ⊓ F11.barPreimage11 D.M V₀ V Xbar) ≤ D.M := by
    rw [F11.Omega1p]
    exact (Subgroup.closure_le D.M).mpr fun x hx => hRle hx.1
  have hkey := ((h1110 V₀ V hH11 p hpp hp2 P hP).2.2 r (by omega) Xbar hXnorm hXel hXcard
    hXc).2.2.2
  have hle : CFSG.Open.pRank p (F11.Omega1p p (P ⊓ ⁅D.M, D.M⁆ ⊓
      F11.barPreimage11 D.M V₀ V Xbar)) ≤ CFSG.Open.pRank p D.M :=
    CFSG.SectionRank.pRank_mono hpp.one_lt hOmega
  have h4 : 4 ≤ CFSG.Open.pRank p D.M :=
    le_trans (by omega : 4 ≤ r / 2 + 1) (le_trans hkey hle)
  exact hSg.four_mem p hpp hp2 h4

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
