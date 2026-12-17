module

public import CFSG.Quasithin.Vol2.Ch8Sec2L828TMB2
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatMB2T
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR3
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatMB2R1
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatMB2R2
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatMB2R3
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatMB2R4
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR2L
public import CFSG.Quasithin.Vol2.Ch8Sec2L82MatR4L
import CFSG.Shared.Quasithin.Background.HLURows
import CFSG.Shared.Quasithin.Vol2.Ch8Sec2L82MatR2L

public section

namespace CFSG.Quasithin.H13.Mat

open CFSG.Open CFSG.Monster.Code CFSG.Quasithin CFSG.Quasithin.H CFSG.Quasithin.H.Mathieu
  CFSG.Quasithin.H.ModChk CFSG.Quasithin.H.ZTrans CFSG.Quasithin.H.Code22 CFSG.Quasithin.H.LU
  CFSG.Quasithin.H.LU24 CFSG.Quasithin.H.Coc24 CFSG.Quasithin.H.L3W9 CFSG.Quasithin.H.L34Z
  CFSG.Quasithin.E3 CFSG.Quasithin.H13 CFSG.Quasithin.H13.L828T CFSG.Quasithin.H13.Ch9.Herm9
  CFSG.Quasithin.H.Coc

@[expose] def MB2Field (n : ℕ) (R : Type) [Ring R] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = n ∧ Nonempty (R ≃+* K)

section Rows

variable {V : Type} [CommGroup V] [Finite V] {H X : Subgroup (MulAut V)}

theorem mb2_828_of_std
    (h1 : MB2Field 4 ↥(commutant (maskSub 9 mbL8_mb) U0
      ((P2 : Subgroup (MulAut W9)) : Set (MulAut W9))))
    (h2 : MB2Field 2 ↥(commutant (maskSub 10 mb2B9) UC
      ((imgC hbQ : Subgroup (MulAut W10)) : Set (MulAut W10))))
    (h3 : MB2Field 4 ↥(commutant (maskSub 11 mb3L10) US
      ((imgCd sxP0 : Subgroup (MulAut W11)) : Set (MulAut W11))))
    (h4 : Nonempty (↥(commutant (maskSub 11 mb4L9) UT
      ((img11 trQ : Subgroup (MulAut W11)) : Set (MulAut W11))) ≃+*
        Matrix (Fin 2) (Fin 2) (ZMod 2))) : MB2_828 := by
  intro V _ _ H X hXN hXe
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨h, hX, hfX⟩ | ⟨h, hX, hfX⟩)
    · obtain ⟨e, hH, hX', -⟩ := row1_transport_mb hXN hXe h hX hfX
      obtain ⟨K, hK, hKf, hKc, hi⟩ := h1
      have hP : perfectCore (img9 ⊓ stabSub (fixV QW9)) = P2 :=
        (congrArg (fun U => perfectCore (img9 ⊓ stabSub U)) fixV_QW9).trans perfectCore_stab_U0
      exact ⟨K, hK, hKf, hKc,
        mb2_iso_of_std e H X hH hX' s828BPrime_img9_QW9 fixV_QW9 hP hi⟩
    · obtain ⟨e, hH, hB, hP, hU⟩ := row3_data hXN hXe h hX hfX
      obtain ⟨K, hK, hKf, hKc, hi⟩ := h3
      exact ⟨K, hK, hKf, hKc, mb2_iso_of_std e H X hH rfl hB hU hP hi⟩
  · rintro ⟨h, hX, hfX⟩
    obtain ⟨e, hH, hB, hP, hU⟩ := row2_data hXN hXe h hX hfX
    obtain ⟨K, hK, hKf, hKc, hi⟩ := h2
    exact ⟨K, hK, hKf, hKc, mb2_iso_of_std e H X hH rfl hB hU hP hi⟩
  · rintro ⟨h, hX, hfX⟩
    obtain ⟨e, hH, hB, hP, hU⟩ := row4_data hXN hXe h hX hfX
    exact mb2_iso_of_std e H X hH rfl hB hU hP h4

end Rows

end CFSG.Quasithin.H13.Mat

namespace CFSG.Quasithin.H13

open CFSG.Quasithin.H13.Mat

theorem mb2_828_proved :
    MB2_828 :=
  mb2_828_of_std mb2_std_row1 mb2_std_row2 mb2_std_row3 mb2_std_row4

end CFSG.Quasithin.H13
