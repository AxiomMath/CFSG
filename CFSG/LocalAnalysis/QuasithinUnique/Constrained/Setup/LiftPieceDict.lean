module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LiftBaumannOrigData

public section

namespace CFSG.QuasithinUnique.Setup.Lift.Piece

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique CFSG.QuasithinUnique.Setup
  CFSG.QuasithinUnique.Setup.Family CFSG.QuasithinUnique.Setup.Layer
  CFSG.QuasithinUnique.Setup.Layer.Actor CFSG.QuasithinUnique.Setup.Offender
  CFSG.QuasithinUnique.Setup.Lift
open scoped Multiplicative MatrixGroups LinearAlgebra.Projectivization commutatorElement

section Dict

variable {G : Type} [Group G] {V : Subgroup G} {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
  (θ : ↥V ≃* Multiplicative W)

theorem mem_modComm_iff' (A : Subgroup (MulAut V)) (u : ↥V) :
    (u : G) ∈ modComm V A ↔ vecOf θ u ∈ commGL (A.map (binPsi θ).toMonoidHom) ⊤ := by
  constructor
  · intro h
    obtain ⟨hV, hv⟩ := mem_modComm_imp θ A h
    exact hv
  · intro h
    have := elOf_mem_modComm' θ A h
    rwa [elOf_vecOf] at this

@[expose] def modCommEquiv' (A : Subgroup (MulAut V)) :
    ↥(modComm V A) ≃* Multiplicative ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) where
  toFun u := Multiplicative.ofAdd
    ⟨vecOf θ ⟨u.1, PieceDel.modComm_le_V V A u.2⟩, (mem_modComm_iff' θ A _).1 u.2⟩
  invFun w := ⟨((elOf θ (Multiplicative.toAdd w).1 : ↥V) : G),
    elOf_mem_modComm' θ A (Multiplicative.toAdd w).2⟩
  left_inv u := by
    apply Subtype.ext
    show ((elOf θ (vecOf θ ⟨u.1, PieceDel.modComm_le_V V A u.2⟩) : ↥V) : G) = u.1
    rw [elOf_vecOf]
  right_inv w := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show vecOf θ ⟨((elOf θ (Multiplicative.toAdd w).1 : ↥V) : G), _⟩ = (Multiplicative.toAdd w).1
    exact vecOf_elOf θ _
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show vecOf θ ⟨u.1 * v.1, _⟩ = vecOf θ ⟨u.1, _⟩ + vecOf θ ⟨v.1, _⟩
    exact vecOf_mul θ ⟨u.1, _⟩ ⟨v.1, _⟩

end Dict

end CFSG.QuasithinUnique.Setup.Lift.Piece
