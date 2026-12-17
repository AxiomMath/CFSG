module

public import CFSG.Sporadic.Mathieu.M11
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M22
public import CFSG.Sporadic.Mathieu.M23
public import CFSG.Sporadic.Mathieu.M24
public import CFSG.Sporadic.J1
public import CFSG.Sporadic.J2
public import CFSG.Sporadic.J4
public import CFSG.Sporadic.HS
public import CFSG.Sporadic.He.Simple
public import CFSG.Sporadic.Ru

public section

namespace CFSG.Quasithin

open CFSG.Blueprint

theorem three_dvd_card_alternating {S : Type} [Group S] {n : ℕ} (h5 : 5 ≤ n) (h8 : n ≤ 8)
    (e : S ≃* alternatingGroup (Fin n)) : 3 ∣ Nat.card S := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  interval_cases n <;> decide

end CFSG.Quasithin
