module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SLFacts
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.LinearInner
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBGeneralLinearSmall
import CFSG.Mathlib.Data.Nat.Factorial.NatCast

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.LocalAnalysis.ComponentInitial

theorem lieCompExport_conjAut (hSL : SLFactorFacts) (hA6 : SLAltSixFacts) {n : ℕ} {k : Type}
    [Field k] [Finite k] (h3 : (3 : k) ≠ 0) {A : GL (Fin n) k} {c : kˣ}
    (hA : A ^ 3 = Matrix.GeneralLinearGroup.scalar (Fin n) c) :
    LieCompExport (ringChar k) (LinearFlag.conjAut n k A) := by
  have h3' : ((3 : ℕ) : k) ≠ 0 := by exact_mod_cast h3
  have data : ∀ K : Subgroup (LinearFlag.projectiveSL n k),
      CFSG.Open.IsComponentOf K (fixSubgroup (LinearFlag.conjAut n k A)) →
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (m : ℕ), 2 ≤ m ∧ ringChar E = ringChar k ∧
        ∃ f : Matrix.SpecialLinearGroup (Fin m) E →* ↥K, Function.Surjective f ∧
          f.ker ≤ Subgroup.center _ ∧
          LieFactorData (ringChar E) (Matrix.SpecialLinearGroup (Fin m) E) := by
    intro K hK
    obtain ⟨E, _, _, m, hm, hchar, f, hf, hker⟩ := linear_inner_component_type h3' hA K hK
    refine ⟨E, inferInstance, inferInstance, m, hm, hchar, f, hf, hker, hSL E m hm ?_⟩
    rintro rfl
    exact four_le_card_of_surjective_sl_two hK.2.2 f hf
  refine ⟨LieSemisimple.perfectInLayer_conjAut h3' hA, fun K hK => ?_, fun ⟨K, hK, ⟨a⟩⟩ => ?_⟩
  · obtain ⟨E, _, _, m, hm, hchar, f, hf, hker, hX⟩ := data K hK
    exact ⟨_, inferInstance, inferInstance, hchar ▸ hX, f, hf, hker⟩
  · exfalso
    obtain ⟨E, _, _, m, hm, hchar, f, hf, hker, hX⟩ := data K hK
    obtain ⟨e⟩ := nonempty_centralQuotient_mulEquiv hX.perfect f hf hker
    obtain ⟨-, h9⟩ := hA6 E m hm ⟨e.trans a⟩
    apply h3'
    have h3E : ringChar k = 3 := hchar.symm.trans (ringChar_eq_three_of_card_nine h9)
    have := CharP.cast_eq_zero k (ringChar k)
    rwa [h3E] at this

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
