module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Fi22
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerBridge

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.Open
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem LieCompsExport.of_congr {q : ℕ} {S G : Type} [Group S] [Group G] (e : S ≃* G)
    {β : MulAut S} (h : LieCompsExport q (MulAut.congr e β)) : LieCompsExport q β := by
  have hfix : fixSubgroup (MulAut.congr e β) = (fixSubgroup β).map (e : S →* G) := by
    ext x
    rw [mem_fixSubgroup]
    refine Iff.trans ?_ (Subgroup.mem_map_equiv (f := e)).symm
    rw [mem_fixSubgroup]
    show e (β (e.symm x)) = x ↔ β (e.symm x) = e.symm x
    exact e.eq_symm_apply.symm
  have hmapc : ∀ {K : Subgroup S}, IsComponentOf K (fixSubgroup β) →
      IsComponentOf (K.map (e : S →* G)) (fixSubgroup (MulAut.congr e β)) := fun hK => by
    rw [hfix]
    exact CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map e hK
  refine ⟨LieSemisimple.perfectInLayer_of_congr e β h.layer, fun K hK => ?_⟩
  obtain ⟨X, _, _, hX, f, hf, hfk⟩ := h.comps _ (hmapc hK)
  let g : ↥(K.map (e : S →* G)) ≃* ↥K :=
    (K.equivMapOfInjective (e : S →* G) e.injective).symm
  refine ⟨X, inferInstance, inferInstance, hX, (g : _ →* ↥K).comp f, g.surjective.comp hf, ?_⟩
  intro x hx
  apply hfk
  rw [MonoidHom.mem_ker] at hx ⊢
  apply g.injective
  rw [map_one]
  exact hx

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
