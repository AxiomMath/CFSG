module

public import CFSG.GH74.QTGen4.DCopy.Quasithin.Vol2.Ch5Statements
public import CFSG.Quasithin.Vol2.Ch5Sec3Statements

namespace CFSG.Quasithin.H13.Sec53F
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [CFSG.GH74.QTGen4.Finite4 G] {T : Subgroup G} {M : Subgroup G} {L : Subgroup G} {V : Subgroup G} {H : Subgroup G} {B : Subgroup G} {D : Subgroup G} {L₂ : Subgroup G} {n : ℕ}

public theorem sec53S_le_K_F4 (h527 : Stmt5_2_7_F4) (hyp : Hyp5_2_4 G T M L V H B D L₂ n) :
    sec53S T L ≤ oTwoUpper H := by
  obtain ⟨-, ⟨-, -, -, hST, hSK, -⟩, -⟩ := h527 G T M L V H B D L₂ n hyp
  rw [show sec53S T L = T ⊓ L from rfl, ← hST, hSK]
  exact inf_le_right

end CFSG.Quasithin.H13.Sec53F
