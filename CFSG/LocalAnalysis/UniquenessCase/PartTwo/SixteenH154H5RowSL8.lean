module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5Red
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5CntSL2
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5SecBridge
public import CFSG.Adapters.StatedSLPerfect
public import CFSG.Models.PGLSimple
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs_2
import CFSG.Shared.Mathlib.Basic.Finite.Prod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.H CFSG.Assembly.LowTwoRank CFSG.Open Subgroup
  CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W]

public theorem s16h_center_eq_bot_of_isSLn_two {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : 2 ≤ m) (h : IsSLn X 2 m) : Subgroup.center X = ⊥ := by
  have : IsSimpleGroup X := s16h_sl8_isSimpleGroup_of_isSLn_two hm h
  have : Group.IsPerfect X := s16h_isPerfect_of_isSLn_two hm h
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center X) with hbot | htop
  · exact hbot
  · exfalso
    have hcomm : ∀ a b : X, a * b = b * a := by
      intro a b
      have ha : a ∈ Subgroup.center X := htop ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm
    have : IsMulCommutative X := ⟨⟨hcomm⟩⟩
    exact (Group.IsPerfect.not_isMulCommutative X) inferInstance

theorem s16h_H5_row_SL2_eight_bridge [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (h : s16h_H5RowSL2 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) 3)
    {q : ℕ} (_hq : q.Prime) (_hq2 : q ≠ 2) {E : Subgroup (MulAut W)}
    (hE : E ≤ A ⊓ normalizer (L : Set (MulAut W))) (hEab : IsElemAbelian q E) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Nat.card K = 8)
      (D : Subgroup (MulAut (StdMod (Fin 2) K))),
      D ≤ natNorm (StatedSL 2 K) ∧
      IsElemAbelian q D ∧
      Nat.card D = Nat.card ↥(autSub E (commSub ⊤ L)) := by
  classical
  have : Finite (MulAut W) := instFiniteMulAut_cFSG
  obtain ⟨hSL, hNat⟩ := h
  obtain ⟨K, hKf, hKfin, hKcard3, hreal⟩ := hNat
  have hKcard : Nat.card K = 8 := by rw [hKcard3]; norm_num
  let : Field K := hKf
  let : Finite K := hKfin
  have hcenter : Subgroup.center ↥L = ⊥ := s16h_center_eq_bot_of_isSLn_two (by norm_num) hSL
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
  have hrealAuto : (FFModel.nat (StatedSL 2 K)).Realizes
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
  refine ⟨K, hKf, hKfin, hKcard,
    (autSec E (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)).map (congrHom e), ?_, ?_, ?_⟩
  · exact le_trans (Subgroup.map_mono (autSec_mono le_sup_left _ _)) hXeN
  · exact IsElemAbelian.map hEsec (congrHom e)
  · rw [Subgroup.card_map_of_injective (congrHom_injective e)]
    exact (s16h_H5_card_autSub_eq_autSec hc hE).symm

theorem s16h_H5_row_SL2_eight_rank [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (h : s16h_H5RowSL2 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) 3) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ E : Subgroup (MulAut W),
      E ≤ A ⊓ normalizer (L : Set (MulAut W)) → IsElemAbelian q E →
      Nat.card ↥(autSub E (commSub ⊤ L)) ≤ q ^ 2 := by
  intro q hq hq2 E hE hEab
  obtain ⟨K, hKf, hKfin, hKcard, D, hDN, hD, hcard⟩ :=
    s16h_H5_row_SL2_eight_bridge hc h hq hq2 hE hEab
  let : Field K := hKf
  let : Finite K := hKfin
  rw [← hcard]
  exact s16h_natNorm_elemAbelian_le_sl2 (K := K) (a := 3) ⟨by norm_num, by norm_num⟩
    (by rw [hKcard]; norm_num) hq hq2 hDN hD

theorem s16h_H5_row_SL2_eight [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (h : s16h_H5RowSL2 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) 3) :
    s16h_H5Block A L :=
  s16h_H5_block_of_autSub (A := A) (L := L) (s16h_H5_row_SL2_eight_rank hc h)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
