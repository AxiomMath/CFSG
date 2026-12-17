module

public import CFSG.Open.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
import CFSG.Shared.Open.Defs_2

public section

namespace GL83.I243

open CFSG.Open Subgroup

theorem dvd_card_center_of_pCore_ne_bot {Q : Type*} [Group Q] [Finite Q] {p : ℕ}
    (hp : p.Prime) (hq : IsQuasisimple Q) (h : CFSG.pCore p Q ≠ ⊥) :
    p ∣ Nat.card (center Q) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := (CFSG.pCore_isPGroup (p := p) (G := Q)).exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h (Subgroup.card_eq_one.mp (by simpa using hn))
  have hdvd : Nat.card (CFSG.pCore p Q) ∣ Nat.card (center Q) :=
    Subgroup.card_dvd_of_le (pCore_le_center hp hq)
  rw [hn] at hdvd
  exact (dvd_pow_self p hn0).trans hdvd

end GL83.I243
