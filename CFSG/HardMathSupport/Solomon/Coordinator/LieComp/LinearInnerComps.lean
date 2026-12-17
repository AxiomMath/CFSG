module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Fi22
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SLFacts
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.LinearInner

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.LocalAnalysis.ComponentInitial

theorem lieCompsExport_conjAut (hSL : SLFactorFacts) {p n : ℕ} {k : Type} [Field k] [Finite k]
    (hpk : (p : k) ≠ 0) {A : GL (Fin n) k} {c : kˣ}
    (hA : A ^ p = Matrix.GeneralLinearGroup.scalar (Fin n) c) :
    LieCompsExport (ringChar k) (LinearFlag.conjAut n k A) := by
  refine ⟨LieSemisimple.perfectInLayer_conjAut hpk hA, fun K hK => ?_⟩
  obtain ⟨E, _, _, m, hm, hchar, f, hf, hker⟩ := linear_inner_component_type hpk hA K hK
  have hX := hSL E m hm (by
    rintro rfl
    exact four_le_card_of_surjective_sl_two hK.2.2 f hf)
  exact ⟨_, inferInstance, inferInstance, hchar ▸ hX, f, hf, hker⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
