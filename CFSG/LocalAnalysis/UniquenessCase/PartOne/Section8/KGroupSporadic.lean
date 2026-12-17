module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.KGroupFacts
public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.List880Rank
public import CFSG.HardMathSupport.Timmesfeld.SporadicRank.Assembly
public import CFSG.Sporadic.Schreier.M23Base
import Certificates.Kernel.LocalQT.SR.Co1
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.Fi22
import Certificates.Kernel.LocalQT.SR.Fi23
import Certificates.Kernel.LocalQT.SR.HN
import Certificates.Kernel.LocalQT.SR.HeLocal
import Certificates.Kernel.LocalQT.SR.J3
import Certificates.Kernel.LocalQT.SR.Ly
import Certificates.Kernel.LocalQT.SR.McL
import Certificates.Kernel.LocalQT.SR.ON
import Certificates.Kernel.LocalQT.SR.Suz
import Certificates.Kernel.LocalQT.SR.Th
import CFSG.Shared.Certificates.Kernel.LocalQT.SR.J2Local
import CFSG.Shared.Certificates.Kernel.LocalQT.SR.RuLocal

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

open CFSG.Open
open CFSG.Blueprint.NativeSporadic
open CFSG.LocalAnalysis.UniquenessCase.UC22

theorem kSporadicThreeRank_holds :
    CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.KSporadicThreeRank := by
  intro X _ _ s h
  have hEq : CFSG.pRank 3 (↥(⊤ : Subgroup X)) = CFSG.Open.pRank 3 (⊤ : Subgroup X) := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top,
      ← CFSG.SectionRank.pRank_eq_pRank_top_subgroup (⊤ : Subgroup X)]
  rw [hEq]
  cases s with
  | M11 =>
    have hlow : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      two_le_pRank_three_of_isSpor_M11 h
    obtain ⟨e⟩ := h
    have hcardX : Nat.card X = 7920 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Mathieu.card_M11
    have hup : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 2 := by
      refine RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card Nat.prime_three ?_
      rw [hcardX]
      norm_num
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 := le_antisymm hup hlow
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | M12 =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .M12) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 95040 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Mathieu.card_M12
    have hcardC : Nat.card (Carrier .M12) = 95040 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .M12)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CFSG.SectionRank.M12_sylow3_cubic_witness
    have h2c : CFSG.pRank 3 (Carrier .M12) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .M12) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .M12)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .M12)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | M22 =>
    have hlow : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      two_le_pRank_three_of_isSpor_M22 h
    obtain ⟨e⟩ := h
    have hcardX : Nat.card X = 443520 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Mathieu.card_M22
    have hup : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 2 := by
      refine RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card Nat.prime_three ?_
      rw [hcardX]
      norm_num
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 := le_antisymm hup hlow
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | M23 =>
    have hlow : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      two_le_pRank_three_of_isSpor_M23 h
    obtain ⟨e⟩ := h
    have hcardX : Nat.card X = 10200960 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Schreier.m23_card
    have hup : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 2 := by
      refine RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card Nat.prime_three ?_
      rw [hcardX]
      norm_num
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 := le_antisymm hup hlow
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | M24 =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .M24) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 244823040 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Mathieu.card_M24
    have hcardC : Nat.card (Carrier .M24) = 244823040 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .M24)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CFSG.SectionRank.M24_sylow3_cubic_witness
    have h2c : CFSG.pRank 3 (Carrier .M24) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .M24) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .M24)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .M24)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | J1 =>
    obtain ⟨e⟩ := h
    have hcardX : Nat.card X = 175560 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.J1.card_J1
    have hup : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 1 := by
      refine RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card Nat.prime_three ?_
      rw [hcardX]
      norm_num
    have hlow : 1 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hcardX]; norm_num)
      exact CFSG.Quasithin.A3Facts.one_le_pRank_of_orderOf Nat.prime_three hx
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 1 := le_antisymm hup hlow
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | J2 =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .J2) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 604800 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.J2.card_J2
    have hcardC : Nat.card (Carrier .J2) = 604800 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .J2)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CertificateChecks.KernelLocalQT.j2_sylow3
    have h2c : CFSG.pRank 3 (Carrier .J2) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .J2) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .J2)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .J2)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | J3 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.j3_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 3 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
        (k := 3) (by norm_num) le_top hE' hcard'
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | J4 =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .J4) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 86775571046077562880 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.J4.card_J4
    have hcardC : Nat.card (Carrier .J4) = 86775571046077562880 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .J4)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CFSG.SectionRank.J4_sylow3_cubic_witness
    have h2c : CFSG.pRank 3 (Carrier .J4) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .J4) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .J4)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .J4)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | HS =>
    have hlow : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      two_le_pRank_three_of_isSpor_HS h
    obtain ⟨e⟩ := h
    have hcardX : Nat.card X = 44352000 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.HS.card_HS
    have hup : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 2 := by
      refine RankThreeTheoremC.TwelveRanksNotLe.pRank_top_le_of_not_dvd_card Nat.prime_three ?_
      rw [hcardX]
      norm_num
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 := le_antisymm hup hlow
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | McL =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.mcl_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | He =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .He) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 4030387200 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.He.card_He
    have hcardC : Nat.card (Carrier .He) = 4030387200 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .He)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CertificateChecks.KernelLocalQT.he_sylow3
    have h2c : CFSG.pRank 3 (Carrier .He) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .He) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .He)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .He)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | Ru =>
    obtain ⟨e⟩ := h
    have : Finite (Carrier .Ru) := Finite.of_equiv X e.toEquiv
    have hcardX : Nat.card X = 145926144000 := by
      rw [Nat.card_congr e.toEquiv]
      exact CFSG.Sporadic.Ru.card_Ru
    have hcardC : Nat.card (Carrier .Ru) = 145926144000 :=
      (Nat.card_congr e.toEquiv).symm.trans hcardX
    have hfac : (Nat.card (Carrier .Ru)).factorization 3 = 3 :=
      CFSG.HardMathSupport.Timmesfeld.SporadicRank.factorization_eq_of_pow_dvd
        Nat.prime_three (by rw [hcardC]; norm_num)
        ⟨by rw [hcardC]; norm_num, by rw [hcardC]; norm_num⟩
    obtain ⟨x, y, -, hx, hy, hz, hzx, hzy, -, -⟩ :=
      CertificateChecks.KernelLocalQT.ru_sylow3
    have h2c : CFSG.pRank 3 (Carrier .Ru) = 2 :=
      CFSG.RankThree.Asc83Table.ex27_pRank (L := Carrier .Ru) hx hy hzx hzy hz hfac
    have h2o : CFSG.Open.pRank 3 (⊤ : Subgroup (Carrier .Ru)) = 2 :=
      (CFSG.SectionRank.pRank_eq_open_pRank_top 3 (Carrier .Ru)).symm.trans h2c
    have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 2 :=
      (CFSG.SectionRank.pRank_top_eq_of_mulEquiv (p := 3) (by norm_num) e).trans h2o
    refine ⟨?_, ?_⟩ <;> simp [hX]
  | Suz =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.suz_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | ONan =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.on_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Co1 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.co1_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Co2 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.co2_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Co3 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.co3_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Fi22 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.fi22_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Fi23 =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.fi23_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Fi24Prime =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CFSG.SectionRank.Fi24prime_elementary_three_rank_four
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | HN =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.hn_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Ly =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.ly_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | Th =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CertificateChecks.KernelLocalQT.th_elem
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | B =>
    obtain ⟨e⟩ := h
    obtain ⟨E, hE, hcard⟩ := CFSG.KC.BM.E35Group.elemAbelian_three_four_B
    have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
      CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
    have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
    have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
      rw [hmap, hcard]
    have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
      le_trans (by norm_num : 3 ≤ 4)
        (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
          (k := 4) (by norm_num) le_top hE' hcard')
    refine ⟨?_, ?_⟩ <;> simp <;> omega
  | M =>
    obtain ⟨e⟩ := h
    by_cases hnt : Nontrivial (Carrier .M)
    · have hntM : Nontrivial CFSG.Blueprint.NativeSporadic.M := hnt
      obtain ⟨E, hE, hcard⟩ :=
        CFSG.SectionRank.M_nontrivial_elementary_three_rank_four hntM
      have hE' : IsElemAbelian 3 (E.map e.symm.toMonoidHom) :=
        CFSG.Open.IsElemAbelian.map hE e.symm.toMonoidHom
      have hmap : Nat.card (E.map e.symm.toMonoidHom) = Nat.card E :=
        Nat.card_congr
          (Subgroup.equivMapOfInjective E e.symm.toMonoidHom e.symm.injective).symm.toEquiv
      have hcard' : Nat.card (E.map e.symm.toMonoidHom) = 3 ^ 4 := by
        rw [hmap, hcard]
      have hX : 3 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) :=
        le_trans (by norm_num : 3 ≤ 4)
          (CFSG.SectionRank.le_pRank (p := 3) (H := ⊤) (E := E.map e.symm.toMonoidHom)
            (k := 4) (by norm_num) le_top hE' hcard')
      refine ⟨?_, ?_⟩ <;> simp <;> omega
    · have : Subsingleton (Carrier .M) := not_nontrivial_iff_subsingleton.mp hnt
      have : Subsingleton X := e.toEquiv.subsingleton
      have hX : CFSG.Open.pRank 3 (⊤ : Subgroup X) = 0 := by
        refine le_antisymm ?_ (Nat.zero_le _)
        refine CFSG.SectionRank.pRank_le (p := 3) (H := ⊤) (k := 0) (by norm_num) ?_
        intro E _ _
        simp
      refine ⟨?_, ?_⟩ <;> simp [hX]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
