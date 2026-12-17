module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Co3Std.CentT.Defs
public import Certificates.Certificate272020
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeAut
public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711Pf2Om0Inv
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.ClassicalInvolution.Q3.Q3TLTO8Inputs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center_3

public section

namespace CFSG.EvenSporadicStandard.Co3Std.CentT

open Subgroup CFSG.Blueprint
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.Certificates.Native
open CFSG.EvenSmallLie.OmegaEight
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Om0
open CFSG.ClassicalInvolution.Q3.O8
open CFSG.ClassicalInvolution.O8Data

section Certified

private theorem card_centralizer_xOm_eq (i : Fin 3) :
    Nat.card (centralizer ({xOm i} : Set omegaT)) =
      Nat.card (CFSG.Sporadic.Schreier.centralizerIn omegaT (mainPerm i)) := by
  have h : (centralizer ({xOm i} : Set omegaT)).map omegaT.subtype =
      CFSG.Sporadic.Schreier.centralizerIn omegaT (mainPerm i) := by
    ext y
    simp only [Subgroup.mem_map, CFSG.Sporadic.Schreier.mem_centralizerIn,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.coe_subtype]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, congrArg Subtype.val hz⟩
    · rintro ⟨hy, hc⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hc, rfl⟩
  rw [← h]
  exact (Subgroup.card_map_of_injective omegaT.subtype_injective).symm

private theorem card_centralizerIn_mainPerm_zero :
    Nat.card (CFSG.Sporadic.Schreier.centralizerIn omegaT (mainPerm 0)) = 110592 :=
  Certificates.certificate272020.2.1

private theorem card_centralizerIn_mainPerm_one :
    Nat.card (CFSG.Sporadic.Schreier.centralizerIn omegaT (mainPerm 1)) = 46080 :=
  Certificates.certificate272020.2.2.1

private theorem card_centralizerIn_mainPerm_two :
    Nat.card (CFSG.Sporadic.Schreier.centralizerIn omegaT (mainPerm 2)) = 3072 :=
  Certificates.certificate272020.2.2.2

theorem o8_card_mulAut {Q : Type} [Group Q] (hQ : LieModel Q .POmegaPlus 4 2 1) :
    Nat.card (MulAut Q) = 6 * Nat.card Q := by
  obtain ⟨e⟩ := nonempty_mulEquiv_omegaT hQ
  calc Nat.card (MulAut Q) = Nat.card (MulAut omegaT) :=
        Nat.card_congr (MulAut.congr e).toEquiv
    _ = 6 * Nat.card Q := by rw [card_mulAut_omegaT, o8_card hQ]

theorem o8_center {Q : Type} [Group Q] (hQ : LieModel Q .POmegaPlus 4 2 1) :
    center Q = ⊥ := by
  obtain ⟨e⟩ := nonempty_mulEquiv_omegaT hQ
  exact GorensteinWalter.center_eq_bot_of_mulEquiv e center_omegaT

theorem o8_card_centralizer {Q : Type} [Group Q] (hQ : LieModel Q .POmegaPlus 4 2 1) {g : Q}
    (hg2 : g * g = 1) (hg1 : g ≠ 1) :
    Nat.card (centralizer ({g} : Set Q)) = 110592 ∨
      Nat.card (centralizer ({g} : Set Q)) = 46080 ∨
      Nat.card (centralizer ({g} : Set Q)) = 3072 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_omegaT hQ
  have ht2 : e g * e g = 1 := by rw [← map_mul, hg2, map_one]
  have ht1 : e g ≠ 1 := fun h => hg1 (e.injective (by rw [h, map_one]))
  obtain ⟨i, α, hα⟩ := om0_h1 (e g) ht2 ht1
  have hQcard : Nat.card (centralizer ({g} : Set Q)) =
      Nat.card (centralizer ({xOm i} : Set omegaT)) := by
    rw [← card_centralizer_equiv e g, ← hα]
    exact (card_centralizer_equiv α (e g)).symm
  rw [hQcard, card_centralizer_xOm_eq i]
  fin_cases i
  · exact Or.inl card_centralizerIn_mainPerm_zero
  · exact Or.inr (Or.inl card_centralizerIn_mainPerm_one)
  · exact Or.inr (Or.inr card_centralizerIn_mainPerm_two)

theorem o8_fixed_large (hO : O8Plus2OuterInvolutions) {Q : Type} [Group Q] [Finite Q]
    (hQ : LieModel Q .POmegaPlus 4 2 1) (σ : MulAut Q) (hσ : σ * σ = 1) :
    4 < Nat.card (fixedSubgroup σ) := by
  by_cases hinner : ∃ q : Q, σ = MulAut.conj q
  · obtain ⟨q, rfl⟩ := hinner
    rw [ComponentClassification.AschbacherComponentInvolution.fixed_conjugation_eq_centralizer]
    have hqq : q * q = 1 := by
      have hconj : MulAut.conj (q * q) = 1 := by rw [map_mul]; exact hσ
      have hmem : q * q ∈ Subgroup.center Q := (HardMathSupport.Dickson.ElementCaseBp.conj_eq_one_iff_mem_center (q * q)).1 hconj
      rw [o8_center hQ] at hmem
      exact Subgroup.mem_bot.1 hmem
    by_cases hq1 : q = 1
    · subst hq1
      have htop : Subgroup.centralizer ({1} : Set Q) = ⊤ := by
        ext x
        simp [Subgroup.mem_centralizer_singleton_iff]
      rw [htop, Subgroup.card_top, o8_card hQ]
      norm_num
    · rcases o8_card_centralizer hQ hqq hq1 with h | h | h <;> rw [h] <;> norm_num
  · exact hO Q hQ σ hσ (fun q hq => hinner ⟨q, hq⟩)

end Certified

end CFSG.EvenSporadicStandard.Co3Std.CentT
