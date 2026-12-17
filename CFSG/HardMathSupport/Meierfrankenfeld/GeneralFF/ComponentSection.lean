module

public import CFSG.HardMathSupport.Meierfrankenfeld.Coordinator.Interfaces
public import CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF.Section
public import CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF.JNormalizesComponents

public section

namespace CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF

open CFSG.RankThree.FFModules CFSG.Quasithin CFSG.QuasithinUnique.Setup
open CFSG.HardMathSupport.Meierfrankenfeld
open scoped commutatorElement

variable {X : Type*} [Group X]


theorem componentSectionProp : Coordinator.ComponentSectionProp := by
  intro X _ _ W _ _ _ ρ hρ _ A hAel hAbest K hK hKA
  have hKc : CFSG.IsComponent K := (CFSG.isComponent_iff_open K).mpr hK
  have hKq : CFSG.IsQuasisimple ↥K := hKc.1
  have hAn : A ≤ Subgroup.normalizer (K : Set X) := fun a ha =>
    bestOffenderSub_le_normalizer_component ρ hρ hKc (le_bestOffenderSub hAel hAbest ha)
  have hKA' : ⁅K, A⁆ = K := Layer.comm_eq_of_quasisimple hKq hAn hKA
  have hfaith : ∀ x : X, (∀ w, ρ x w = w) → x = 1 := fun x hx =>
    hρ (by ext w; simp [hx w])
  have hK0 : K ≠ ⊥ := fun h => hKA (by rw [h]; simp)
  have hKnt : ¬ K ≤ cenOn ρ K ⊤ := fun h => hK0 (eq_bot_iff.mpr fun k hk =>
    (Subgroup.mem_bot).mpr (hfaith k fun w => (h hk).2 w Submodule.mem_top))
  have hb : IsBestOffenderOn ρ A ⊤ :=
    (isBestOffender_iff_on ρ A (fun a _ ha => hfaith a ha)).mp ⟨hAel, hAbest⟩
  obtain ⟨W', hW'1, hW'2, Lb, Eb, hsq, hirr, hq, hE0, hEel, hEq, hEN, hoff, ψ, hψ⟩ :=
    exists_irrSection ρ K A hKq hAel hAn hKA' hKnt hb
  have hrange : (Lb.subtype.comp ψ).range = Lb := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hψ, Subgroup.map_top,
      Subgroup.range_subtype]
  refine ⟨W', hW'1, hW'2, Lb.subtype.comp ψ, Eb, hsq, ?_, ?_, ?_, hE0, hEel, hEq, hoff⟩
  · rw [hrange]
    have := CFSG.LocalCores.isQuasisimple_nontrivial hq
    exact (Subgroup.nontrivial_iff_ne_bot Lb).mp inferInstance
  · rw [hrange]; exact hirr
  · rw [hrange]; exact hEN

end CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF
