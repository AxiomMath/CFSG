module

public import CFSG.Quasithin.Background.F918Z0Def
import CFSG.Quasithin.Background.F918Z5BDens

namespace CFSG.Quasithin.SwapModel
open scoped Matrix
variable {V : Type} [CommGroup V] {D : Subgroup (MulAut V)} {X : Subgroup (MulAut V)} {F : Type} [Field F] {d : ℕ} {r : ℕ} {β : V ≃* Multiplicative (Matrix (Fin d) (Fin r) F)} {ρ : ↥D →* Matrix.GeneralLinearGroup (Fin d) F} {σ : ↥X →* Matrix.GeneralLinearGroup (Fin r) F}

public theorem closure_rho_eq_top (hd : 0 < d) (hM : IsMatModel D X β ρ σ) :
    AddSubgroup.closure (Set.range fun g : ↥D =>
      ((ρ g : Matrix.GeneralLinearGroup (Fin d) F) : Matrix (Fin d) (Fin d) F)) = ⊤ := by
  refine SqModel.closure_eq_top_of_irr_of_comm hd ⟨1, by simp⟩ ?_ ?_ ?_
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨g * h, by simp⟩
  · intro W hW
    exact hM.I_irr W fun g w hw => hW _ ⟨g, rfl⟩ w hw
  · intro φ hφ
    exact hM.comm_F φ fun g w => hφ _ ⟨g, rfl⟩ w

end CFSG.Quasithin.SwapModel
