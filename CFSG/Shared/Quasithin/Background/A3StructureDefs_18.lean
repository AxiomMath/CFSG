module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.Quasithin.E2
variable {A : Type} {B : Type} [Group A] [Group B]

public theorem isMaxParabolic2_map_equiv (e : A ≃* B) {P : Subgroup A} (h : IsMaxParabolic2 ⊤ P) :
    IsMaxParabolic2 ⊤ (P.map e.toMonoidHom) := by
  obtain ⟨hP, hne, hmax⟩ := h
  refine ⟨H13.L829N.s9g2_isParabolic_map_top e hP, fun h1 => hne ?_, fun Q hQ hQne hPQ => ?_⟩
  · rw [← map_symm_map_equiv e P, h1, Subgroup.map_top_of_surjective _ e.symm.surjective]
  · have h2 := hmax (Q.map e.symm.toMonoidHom) (H13.L829N.s9g2_isParabolic_map_top e.symm hQ)
      (fun h3 => hQne (by
        rw [← LocalAnalysis.WeakClosure81.w183finSp44Pair_map_map_symm e Q, h3, Subgroup.map_top_of_surjective _ e.surjective]))
      (by rw [← map_symm_map_equiv e P]; exact Subgroup.map_mono hPQ)
    rw [← LocalAnalysis.WeakClosure81.w183finSp44Pair_map_map_symm e Q, h2]

end CFSG.Quasithin.E2
