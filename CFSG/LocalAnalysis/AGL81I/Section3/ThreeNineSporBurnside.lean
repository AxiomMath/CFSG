module

public import Mathlib.GroupTheory.Frattini
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
import CFSG.RankThree.GroupTheory.SteinbergBKFrattiniOuterPrimeBound
import CFSG.GH74.Generic.S45.AutCard
import CFSG.Shared.GH74.Generic.S45.AutCard

public section

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporBig

theorem exists_card_mulAut_dvd_of_isPGroup {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P) :
    ∃ r s : ℕ, p ^ r ≤ Nat.card P ∧
      Nat.card (MulAut P) ∣ p ^ s * ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  obtain ⟨r, hr⟩ := (hP.to_quotient (frattini P)).exists_card_eq
  obtain ⟨s, hs⟩ := CFSG.RankThree.GroupTheory.SteinbergBK.card_mulAut_dvd_pow_mul_card_GL hP hr
  refine ⟨r, s, ?_, ?_⟩
  · rw [← hr]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _)
  · rwa [Matrix.card_GL_field, ZMod.card] at hs

theorem exists_card_dvd_of_centralizer_pCore_le {X : Type*} [Group X] [Finite X]
    {p : ℕ} [Fact p.Prime]
    (hC : Subgroup.centralizer (CFSG.pCore p X : Set X) ≤ CFSG.pCore p X) :
    ∃ r s : ℕ, p ^ r ≤ Nat.card (CFSG.pCore p X) ∧
      Nat.card X ∣ p ^ s * ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  have := CFSG.pCore_normal (p := p) (G := X)
  have hPp : IsPGroup p (CFSG.pCore p X) := CFSG.pCore_isPGroup
  obtain ⟨r, s, hr, hs⟩ := exists_card_mulAut_dvd_of_isPGroup hPp
  obtain ⟨a, ha⟩ := (hPp.to_le hC).exists_card_eq
  refine ⟨r, a + s, hr, ?_⟩
  refine (card_dvd_card_centralizer_mul_card_mulAut (CFSG.pCore p X)).trans ?_
  rw [ha, pow_add, mul_assoc]
  exact mul_dvd_mul_left _ hs

end CFSG.LocalAnalysis.AGL81I.Section3.SporBig
