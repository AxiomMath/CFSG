module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtH23P4RowSporBase
public import CFSG.Quasithin.EmptyFaithful.GoldschmidtH23P4OutSpor
public import CFSG.Quasithin.Vol2.KGFactAutSylowM23
import Certificates.Kernel.M23Dc.O2

public section

namespace CFSG.Quasithin.H23P4

open CFSG.Quasithin.H13.KGSporLat
open CFSG.Sporadic.Mathieu


theorem rowOK_of_isSporadic_M23 {X : Type} [Group X] [Finite X] (h : IsSporadic .M23 X) :
    RowOK X := by
  have hout := CFSG.Quasithin.H23Out.out5Pow_of_isSporadic_M23 h
  obtain ⟨e⟩ := h
  have hsimp : IsSimpleGroup (CFSG.Blueprint.NativeSporadic.Carrier .M23) := fam_m23_simplicity.2.2
  have hX : IsSimpleGroup X := MulEquiv.isSimpleGroup e
  have hcard : Nat.card X = 2 ^ 7 * 79695 := by
    rw [Nat.card_congr e.toEquiv]
    exact CFSG.Sporadic.Schreier.m23_card.trans (by norm_num)
  have hmems : ∀ r ∈ m23Mems, r.order = 2 ^ 7 ∨ 3 ∣ r.order := by decide +kernel
  refine rowOK_of_rows hX (by norm_num) (by norm_num) (by norm_num) hcard ?_ hout
  intro T Y hT hTY
  rcases KD.M23Dc.m23K_overgroups ⟨e⟩ hT hTY with hY | ⟨r, hr, hord, -, -⟩
  · exact Or.inl hY
  · exact Or.inr (by rw [hord]; exact hmems r hr)

end CFSG.Quasithin.H23P4
