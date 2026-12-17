module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSInputs
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LayerQ1

namespace CFSG.StandardType.ZS
open CFSG.QuasithinUnique.Setup.Layer

public lemma owNm_conj_mem_classRefl {p : ℕ} (hp : p.Prime) {U V : Type} [AddCommGroup U]
    [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V] {Q : QuadraticForm (ZMod p) U}
    {Q' : QuadraticForm (ZMod p) V} (e : U ≃ₗ[ZMod p] V) (he : ∀ v, Q' (e v) = Q v)
    {c : ZMod p} {t : U ≃ₗ[ZMod p] U} (ht : t ∈ ClassRefl p Q c) :
    e.symm.trans (t.trans e) ∈ ClassRefl p Q' c := by
  have : Fact p.Prime := ⟨hp⟩
  change autConj e t ∈ ClassRefl p Q' c
  rcases ht with ⟨hr, hiso, a, hQa, hta⟩
  refine ⟨⟨?_, ?_⟩, ?_, e a, ?_, ?_⟩
  · rw [← map_mul, hr.1, map_one]
  · have hrange : LinearMap.range
        (((autConj e t : V ≃ₗ[ZMod p] V) : V →ₗ[ZMod p] V) - LinearMap.id) =
        Submodule.map ((e : U ≃ₗ[ZMod p] V) : U →ₗ[ZMod p] V)
          (LinearMap.range (((t : U ≃ₗ[ZMod p] U) : U →ₗ[ZMod p] U) - LinearMap.id)) := by
      ext y
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨t (e.symm x) - e.symm x, ⟨e.symm x, rfl⟩, ?_⟩
        rw [← hx]
        simp [autConj_apply, sub_eq_add_neg]
      · rintro ⟨w, ⟨u, hu⟩, hw⟩
        refine ⟨e u, ?_⟩
        rw [← hw, ← hu]
        simp [autConj_apply, sub_eq_add_neg]
    rw [hrange, LinearEquiv.finrank_map_eq, hr.2]
  · intro v
    calc Q' (autConj e t v) = Q (t (e.symm v)) := by rw [autConj_apply, he]
      _ = Q (e.symm v) := hiso _
      _ = Q' v := by rw [← he (e.symm v), e.apply_symm_apply]
  · rw [he, hQa]
  · rw [autConj_apply, e.symm_apply_apply, hta, map_neg]

end CFSG.StandardType.ZS
