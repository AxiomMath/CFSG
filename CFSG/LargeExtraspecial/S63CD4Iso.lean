module

public import CFSG.Quasithin.Recognition.CertD4Bridge
public import CFSG.Quasithin.Recognition.CertTrialityModel
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.LargeExtraspecial.S63

open CFSG.Blueprint CFSG.Quasithin
open CFSG.Open (quasithinRootElt quasithinD4Root quasithinTrialityD4Two quasithinTrialityGens)

theorem nonempty_quasithinTrialityD4Two_equiv :
    Nonempty (quasithinTrialityD4Two ≃* trialityGroup8) := by
  let e := gf8EquivGaloisField
  let f : GaloisField 2 3 →+* GF8 := e.symm.toRingHom
  let g : GF8 →+* GaloisField 2 3 := e.toRingHom
  let ψ : GL (Fin 8) (GaloisField 2 3) →* GL (Fin 8) GF8 := Matrix.GeneralLinearGroup.map f
  have hinj : Function.Injective ψ := by
    refine Units.map_injective (f := (f.mapMatrix : Matrix (Fin 8) (Fin 8) (GaloisField 2 3) →+*
      Matrix (Fin 8) (Fin 8) GF8).toMonoidHom) ?_
    intro M N h
    exact Matrix.map_injective e.symm.injective h
  have hset : ψ '' {A : GL (Fin 8) (GaloisField 2 3) |
      (A : Matrix (Fin 8) (Fin 8) (GaloisField 2 3)) ∈ quasithinTrialityGens} =
      {A : GL (Fin 8) GF8 | (A : Matrix (Fin 8) (Fin 8) GF8) ∈ trialityGens8} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      rcases hA with ⟨a, s, hs⟩ | ⟨s, hs⟩
      · refine Or.inl ⟨f a, s, ?_⟩
        show ((Matrix.GeneralLinearGroup.map f A : GL (Fin 8) GF8) :
          Matrix (Fin 8) (Fin 8) GF8) = _
        rw [coe_map_gl, hs, Quasithin.map_rootProd]
        rfl
      · refine Or.inr ⟨s, ?_⟩
        show ((Matrix.GeneralLinearGroup.map f A : GL (Fin 8) GF8) :
          Matrix (Fin 8) (Fin 8) GF8) = _
        rw [coe_map_gl, hs, Quasithin.d4b_map_rootElt, map_one]
        rfl
    · intro hB
      let A : GL (Fin 8) (GaloisField 2 3) := Matrix.GeneralLinearGroup.map g B
      have hA : (A : Matrix (Fin 8) (Fin 8) (GaloisField 2 3)) =
          (B : Matrix (Fin 8) (Fin 8) GF8).map g := coe_map_gl g B
      have hψA : ψ A = B := by
        apply Units.ext
        show ((Matrix.GeneralLinearGroup.map f A : GL (Fin 8) GF8) :
          Matrix (Fin 8) (Fin 8) GF8) = _
        rw [coe_map_gl, hA, Matrix.map_map]
        ext i j
        simp [f, g]
      refine ⟨A, ?_, hψA⟩
      rcases hB with ⟨a, s, hs⟩ | ⟨s, hs⟩
      · refine Or.inl ⟨g a, s, ?_⟩
        rw [hA, hs]
        exact Quasithin.map_rootProd g a s
      · refine Or.inr ⟨s, ?_⟩
        rw [hA, hs]
        show (quasithinRootElt (quasithinD4Root 1 s) (1 : GF8)).map g = _
        rw [Quasithin.d4b_map_rootElt, map_one]
  have hmap : quasithinTrialityD4Two.map ψ = trialityGroup8 := by
    rw [quasithinTrialityD4Two, trialityGroup8, MonoidHom.map_closure, hset]
  exact ⟨(Subgroup.equivMapOfInjective _ ψ hinj).trans (MulEquiv.subgroupCongr hmap)⟩

theorem nonempty_equiv_trialityGroup8
    (X : Type) [Group X] (h : LieModel X .trialityD4 0 2 1) :
    Nonempty (X ≃* trialityGroup8) := by
  obtain ⟨e1⟩ := trialityD4ModelBridge_of_lieModel X h
  obtain ⟨e2⟩ := nonempty_quasithinTrialityD4Two_equiv
  exact ⟨e1.trans e2⟩

end CFSG.LargeExtraspecial.S63
