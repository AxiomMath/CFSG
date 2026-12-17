module

public import CFSG.Quasithin.H13.LocDblOdd
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique
open CFSG.QuasithinUnique.K1.SporadicPerm hiding img keyNat
open CFSG.Quasithin.H13.LocDbl.DcNative CFSG.Quasithin.H13.LocDbl.Dc

variable {Γ : Type} [Group Γ]

theorem sylowNoDouble_of_overgroups [Finite Γ] {R : Subgroup Γ} (hR : IsSylowTwoOf R ⊤)
    {L : List ℕ} (hL : ∀ N ∈ L, N ≠ 0 ∧ (N.primeFactors.filter fun r => r ^ 2 ∣ N).card ≤ 2)
    (h : ∀ Y : Subgroup Γ, R ≤ Y → Y ≠ ⊤ → ∃ N ∈ L, Nat.card Y ∣ N) : SylowNoDouble Γ := by
  refine sylowNoDouble_of_sylow hR fun Y hRY hY => ?_
  obtain ⟨N, hN, hdvd⟩ := h Y hRY hY
  exact noIsoDouble_of_card_dvd (hL N hN).1 hdvd (hL N hN).2

end CFSG.Quasithin.H13.LocDbl

end
