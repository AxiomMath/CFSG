module

public import CFSG.GH74.Uniqueness.Bender.Models
public import CFSG.Quasithin.Background.OddCentralKerSylowTI

namespace CFSG.Quasithin.Stroth
open CFSG.Quasithin
open CFSG.GH74.Uniqueness.Bender
open scoped Pointwise

public theorem BenderType.sylowTwoTI {K : Type} [Group K] [Finite K]
    {n i e : ℕ} (h : BenderType K n i e) : SylowTwoTI K := by
  intro P Q hPQ
  obtain ⟨t, hc⟩ := h.exists_benderCore P
  by_contra hne
  exact hPQ (hc.sylow_eq_of_ne_bot hne inf_le_left inf_le_right).symm

end CFSG.Quasithin.Stroth
