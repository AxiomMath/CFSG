module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5SecBridge
public import CFSG.Quasithin.Background.HStandard
import CFSG.LocalAnalysis.UniquenessCase.UC22P22finA
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section18.EighteenThirteen
import CFSG.LocalAnalysis.UniquenessCase.UC22P22ya
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.Shared.LocalAnalysis.UniquenessCase.UC22P22d
import CFSG.Shared.Mathlib.Basic.Finite.Prod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.H CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W]

theorem s16h_H5_bridge_omegaMinus4 [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) {m : ℕ}
    (h : s16h_H5RowO4 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) m)
    {q : ℕ} (_hq : q.Prime) (_hq2 : q ≠ 2) {E : Subgroup (MulAut W)}
    (hE : E ≤ A ⊓ normalizer (L : Set (MulAut W))) (hEab : IsElemAbelian q E) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2) (b c : K) (_ : Nat.card K = 2 ^ m)
      (_ : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
      (D : Subgroup (MulAut (StdMod (Fin (2 - 1) ⊕ Fin (2 - 1) ⊕ Fin 2) K))),
      D ≤ natNorm (StatedOmega (StatedQuadMinus 2 K b c)) ∧ IsElemAbelian q D ∧
      Nat.card D = Nat.card ↥(autSub E (commSub ⊤ L)) := by
  classical
  have : Finite (MulAut W) := instFiniteMulAut_cFSG
  obtain ⟨hO4, hNat⟩ := h
  obtain ⟨-, K, hKf, hKfin, b, c, hKcard, hbc, hreal⟩ := hNat
  let : Field K := hKf
  let : Finite K := hKfin
  have hm1 : 1 ≤ m := one_le_of_card_field hKcard
  have hchar : CharP K 2 := ASVolI.burnsideB49_charP_two hm1 hKcard
  have hcenter : Subgroup.center ↥L = ⊥ := by
    have hL2 : IsL2 ↥L (2 * m) := KOB.isL2_of_isOmegaMinus_four hm1 hO4
    exact P22y.center_eq_bot_of_isL2Ev (P22fin.isL2Ev_of_isL2 hL2).1
  have hfaith : L ⊓ centSec (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) = ⊥ :=
    s16h_H5_faithful_on_quotient hc hcenter
  have hLU : L ≤ stabSub (commSub ⊤ L) := s16t_elev_le_stabSub_commSub L
  have hLfix : L ≤ stabSub (fixV L) := s16h_le_stabSub_fixV L
  have hLZ : L ≤ stabSub (commSub ⊤ L ⊓ fixV L) :=
    fun l hl => s16h_stabSub_inf (hLU hl) (hLfix hl)
  have hEN : E ≤ normalizer (L : Set (MulAut W)) := fun e he => (mem_inf.mp (hE he)).2
  have hEU : E ≤ stabSub (commSub ⊤ L) := fun e he =>
    s16h_zresGroup_commSub_stab (hEN he)
  have hEfix : E ≤ stabSub (fixV L) := fun e he =>
    Inputs1719.Thm14_5.mem_stabSub_fixV_of_mem_normalizer (hEN he)
  have hEZ : E ≤ stabSub (commSub ⊤ L ⊓ fixV L) :=
    fun e he => s16h_stabSub_inf (hEU he) (hEfix he)
  have hrealAuto : (FFModel.nat (StatedOmega (StatedQuadMinus (4 / 2) K b c))).Realizes
      (autSec L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L))
      (⊤ : Subgroup (Sec (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L))) ⊥ :=
    s16h_realizes_autSec_of_realizes inf_le_left hLU hLZ hfaith hreal
  have hLX : autSec L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) ≤
      autSec (E ⊔ L) (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) :=
    autSec_mono le_sup_right _ _
  have hXN : autSec (E ⊔ L) (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) ≤
      normalizer ((autSec L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) :
        Subgroup (MulAut (Sec (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)))) :
          Set (MulAut (Sec (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)))) :=
    s16h_autSec_le_normalizer hLU hLZ (sup_le hEU hLU) (sup_le hEZ hLZ)
      (sup_le hEN Subgroup.le_normalizer)
  obtain ⟨e, -, hXeN⟩ := exists_transport_natural hrealAuto hLX hXN
  set X₀ : Subgroup (MulAut W) := stabSub (commSub ⊤ L) ⊓ stabSub (commSub ⊤ L ⊓ fixV L)
    with hX₀def
  have hX₀U : X₀ ≤ stabSub (commSub ⊤ L) := inf_le_left
  have hX₀Z : X₀ ≤ stabSub (commSub ⊤ L ⊓ fixV L) := inf_le_right
  have hEX₀ : E ≤ X₀ := le_inf hEU hEZ
  have hEsec : IsElemAbelian q (autSec E (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)) := by
    have hmap := IsElemAbelian.map (hEab.subgroupOf X₀)
      (CFSG.Quasithin.B5.secHom X₀ hX₀U hX₀Z)
    rwa [CFSG.Quasithin.B5.map_secHom_eq_autSec X₀ hX₀U hX₀Z hEX₀] at hmap
  refine ⟨K, hKf, hKfin, hchar, b, c, hKcard, hbc,
    (autSec E (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)).map (congrHom e), ?_, ?_, ?_⟩
  · exact le_trans (Subgroup.map_mono (autSec_mono le_sup_left _ _)) hXeN
  · exact IsElemAbelian.map hEsec (congrHom e)
  · rw [Subgroup.card_map_of_injective (congrHom_injective e)]
    exact (s16h_H5_card_autSub_eq_autSec hc hE).symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
