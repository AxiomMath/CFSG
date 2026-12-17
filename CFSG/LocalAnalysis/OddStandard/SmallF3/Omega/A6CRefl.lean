module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.FFClassModelAux1
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.T5Frame

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V} {ι : Type} [Fintype ι] [DecidableEq ι] {c : ZMod 3}

omit [FiniteDimensional (ZMod 3) V] in
theorem a6c_invDim_signChange_single (fr : NFrame Q ι c) (i : ι) :
    invDim (fr.signChange {i}) = 1 := by
  simp only [invDim]
  rw [ffMono_commSp_signChange fr {i}, NFrame.finrank_span_frame fr {i}, Finset.card_singleton]

theorem a6c_signChange_KM2 (hdim : Module.finrank (ZMod 3) V = 6) (fr : NFrame Q ι c) (i : ι) :
    KM2 (QuotientGroup.mk (orthToSim Q (fr.signChange {i}))) := by
  have htt := fr.signChange_mul_self {i}
  have hd := a6c_invDim_signChange_single fr i
  refine ⟨invSign (fr.signChange {i}), toProj Q (fr.signChange {i}), rfl, ?_,
    fr.signChange {i}, htt, Prod.ext hd rfl, rfl⟩
  intro h
  rcases fg_toProj_eq_or (h.trans (map_one (toProj Q)).symm) with h1 | h1
  · have h0 := (invDim_eq_zero_iff htt).mpr h1
    omega
  · have h6 := (invDim_eq_finrank_iff htt).mpr (by rwa [mul_one] at h1)
    omega

end CFSG.OddStandard.SmallF3.Omega
