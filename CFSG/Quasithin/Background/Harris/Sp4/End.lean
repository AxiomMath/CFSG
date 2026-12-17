module

public import CFSG.Quasithin.Background.Harris.Sp4.Setup
public import CFSG.Quasithin.Background.Harris.OrdinaryProofs.SchurEnd

public section

namespace CFSG.Quasithin.G11.Harris.Sp4

open CFSG.Open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
open CFSG.QuasithinUnique.Setup.SL2Modules

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem natCard_endCommutant_eq {F : Type} [Field F] (L : Subgroup (GLV V))
    (φ : ↥L ≃* antiSp F) :
    Nat.card (endCommutant L) =
      Nat.card (EndRing (CFSG.Quasithin.B42Sp4.repOf (piOf L φ))) := by
  set ρ := CFSG.Quasithin.B42Sp4.repOf (piOf L φ) with hρ
  have hρapply : ∀ g v, ρ g v = ((φ.symm g : ↥L) : GLV V) v := fun g v => rfl
  have hmem : ∀ f : Module.End (ZMod 2) V,
      f ∈ endCommutant L ↔ ∀ g v, f (ρ g v) = ρ g (f v) := by
    intro f
    constructor
    · intro hf g v
      rw [hρapply, hρapply]
      exact CFSG.Quasithin.Background.Harris.OrdinaryProofs.endCommutant_apply_comm hf
        (φ.symm g).2 v
    · intro hf
      rw [endCommutant, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨h, hh, rfl⟩
      ext v
      have := hf (φ ⟨h, hh⟩) v
      rw [hρapply, hρapply, MulEquiv.symm_apply_apply] at this
      simpa [mul_apply_eq_comp] using this.symm
  have hmem' := mem_endRing_iff ρ
  let toEnd : EndRing ρ → endCommutant L := fun ψ =>
    ⟨ψ.restrictScalars (ZMod 2), (hmem _).2 ((hmem' _).1 ⟨ψ, rfl⟩)⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective toEnd ⟨fun a b hab => ?_, fun f => ?_⟩
  · apply LinearMap.ext
    intro v
    exact congrArg (fun f : endCommutant L => (f : Module.End (ZMod 2) V) v) hab
  · obtain ⟨ψ, hψ⟩ := (hmem' f.1).2 ((hmem _).1 f.2)
    refine ⟨ψ, Subtype.ext (LinearMap.ext fun v => ?_)⟩
    exact congrFun hψ v

end CFSG.Quasithin.G11.Harris.Sp4
