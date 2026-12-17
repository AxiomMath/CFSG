module

import CFSG.Quasithin.MS93.S4A432F
public import CFSG.Quasithin.MS93.ML3Sec
public import CFSG.Quasithin.MS93.S4ASL3

public section

namespace CFSG.Quasithin.MS93.S45U

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Matrix

section DualFix

variable {F : Type} [Field F]

end DualFix

section NatCount

variable {Γ : Type} [Group Γ] {F : Type} [Field F]

open NatSec in
theorem dualFix_of_comm {L V K Q : Subgroup Γ} {ψ : ↥L →* ↥(StatedSL 3 F)}
    (N : NatSec L V K ψ true) (_hQL : Q ≤ L) {v : Γ} (hv : v ∈ V)
    (hC : ∀ t ∈ Q, ⁅v, t⁆ ∈ K) :
    ∀ a ∈ natImage ψ Q, CFSG.Quasithin.MS93.dualMat a *ᵥ N.coord v = N.coord v := by
  intro a ha
  obtain ⟨s, hs, rfl⟩ := mem_natImage.mp ha
  have hcomm := hC (s : Γ) hs
  have e : ⁅v, (s : Γ)⁆ = v * ((s : Γ) * v * (s : Γ)⁻¹)⁻¹ := by
    rw [commutatorElement_def]; group
  have hmem : ⁅v, (s : Γ)⁆ ∈ V := by
    rw [e]
    exact V.mul_mem hv (V.inv_mem (N.conj_mem s hv))
  have h0 : N.coord ⁅v, (s : Γ)⁆ = 0 := (N.coord_eq_zero_iff hmem).mpr hcomm
  rw [e, N.coord_mul hv (V.inv_mem (N.conj_mem s hv)), N.coord_inv (N.conj_mem s hv),
    N.coord_conj s hv, natAct_true] at h0
  exact (add_neg_eq_zero.mp h0).symm

end NatCount

end CFSG.Quasithin.MS93.S45U
