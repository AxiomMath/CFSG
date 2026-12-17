module

public import CFSG.LocalAnalysis.StandardType.GGGraphNonePrimFamily
public import CFSG.LocalAnalysis.StandardType.GGPSLGraphDefs
import CFSG.LocalAnalysis.StandardType.GGBlockEmbed
import CFSG.Mathlib.GroupTheory.IsPerfect

namespace CFSG.StandardType
open CFSG.StandardType.ClassicalPosition
open Matrix

public lemma pslBTg3_SL_embed {n : ℕ} {K : Type} [Field K] [Finite K] [CharP K 2]
    {G : Matrix (Fin n) (Fin n) K} {B : GL (Fin n) K} (S : PSLGraphSetting n K G B)
    (P : Finset (Matrix (Fin n) (Fin n) K)) (hP : PrimFamily (pslAlg B) P)
    (e : Matrix (Fin n) (Fin n) K) (he : e ∈ P) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (k : ℕ),
      Nat.card F = Nat.card K ^ blockDegree (pslAlg B) e ∧
      Matrix.rank e = blockDegree (pslAlg B) e * k ∧ 0 < k ∧
      (Group.IsPerfect (Matrix.SpecialLinearGroup (Fin k) F) →
        ∃ φ : Matrix.SpecialLinearGroup (Fin k) F →* ↥(pslBlock B e),
          Function.Injective φ) := by
  obtain ⟨F, hFld, hAlg, hFin, hChar, π, hM, hT, ψ, -, -, hdim, hcard, -, hrank, hpos, hψinj,
    -, hψfix, -, hψB⟩ := exists_blockEmbed S.odd rfl ((hP.1 e).1 he)
  let : Field F := hFld
  let : Algebra K F := hAlg
  let : Module F (LinearMap.range e.mulVecLin) := hM
  let : IsScalarTower K F (LinearMap.range e.mulVecLin) := hT
  refine ⟨F, hFld, hFin, hChar, Module.finrank F (LinearMap.range e.mulVecLin), hcard, ?_, hpos,
    ?_⟩
  · rw [hrank, hdim]
  · intro hperf
    have : Module.Finite K (LinearMap.range e.mulVecLin) := Module.Finite.of_finite
    have : Module.Finite F (LinearMap.range e.mulVecLin) :=
      Module.Finite.of_restrictScalars_finite K F (LinearMap.range e.mulVecLin)
    let b : Module.Basis (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F
        (LinearMap.range e.mulVecLin) := Module.finBasis F (LinearMap.range e.mulVecLin)
    let A0 : Type := Fin (Module.finrank F (LinearMap.range e.mulVecLin)) → F
    let iotaBar : Matrix.SpecialLinearGroup
        (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →* (A0 ≃ₗ[F] A0) :=
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F A0).toMonoidHom).comp
        ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp (Matrix.SpecialLinearGroup.toGL))
    have hIotaBar : Function.Injective iotaBar := by
      intro g h hgh
      exact SpecialLinearGroup.toGL_injective
        (Matrix.GeneralLinearGroup.toLin.injective
          ((LinearMap.GeneralLinearGroup.generalLinearEquiv F A0).injective hgh))
    let c : A0 ≃ₗ[F] LinearMap.range e.mulVecLin := b.equivFun.symm
    let conjC : (A0 ≃ₗ[F] A0) ≃*
        (LinearMap.range e.mulVecLin ≃ₗ[F] LinearMap.range e.mulVecLin) :=
      { toFun := fun e => c.symm.trans (e.trans c)
        invFun := fun e => c.trans (e.trans c.symm)
        left_inv := fun e => by
          apply LinearEquiv.ext
          intro w
          simp [LinearEquiv.trans_apply]
        right_inv := fun e => by
          apply LinearEquiv.ext
          intro w
          simp [LinearEquiv.trans_apply]
        map_mul' := fun e f => by
          apply LinearEquiv.ext
          intro w
          simp [LinearEquiv.trans_apply] }
    let iota : Matrix.SpecialLinearGroup
        (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →*
        (LinearMap.range e.mulVecLin ≃ₗ[F] LinearMap.range e.mulVecLin) :=
      conjC.toMonoidHom.comp iotaBar
    have hIo : Function.Injective iota := conjC.injective.comp hIotaBar
    let A : Matrix.SpecialLinearGroup (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →*
        GL (Fin n) K := ψ.comp iota
    have : Group.IsPerfect
        (Matrix.SpecialLinearGroup (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F) :=
      hperf
    have htriv : (Matrix.GeneralLinearGroup.det.comp A) = 1 :=
      pslB2d_hom_trivial_of_perfect (Matrix.GeneralLinearGroup.det.comp A)
    have hdet : ∀ g : Matrix.SpecialLinearGroup
        (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F,
        (A g : Matrix (Fin n) (Fin n) K).det = 1 := by
      intro g
      have h := congrArg (fun f : Matrix.SpecialLinearGroup
          (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →* Kˣ => f g) htriv
      simpa using congrArg Units.val h
    let slgHom : Matrix.SpecialLinearGroup
        (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →*
        Matrix.SpecialLinearGroup (Fin n) K :=
      { toFun := fun g => ⟨(A g : Matrix (Fin n) (Fin n) K), hdet g⟩
        map_one' := by
          apply Subtype.ext
          rw [Matrix.SpecialLinearGroup.coe_one]
          exact congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K)) (map_one A)
        map_mul' := fun g h => by
          apply Subtype.ext
          exact congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
            (map_mul A g h) }
    have hmemP : ∀ g, slgHom g ∈ pslBlock B e := by
      intro g
      refine Subgroup.mem_comap.mpr (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
      · rw [Subgroup.mem_centralizer_iff]
        intro hB hBhB
        rw [Set.mem_singleton_iff] at hBhB
        subst hB
        apply Units.ext
        rw [Units.val_mul, Units.val_mul]
        exact (hψB (iota g)).symm
      · exact hψfix (iota g)
    let φ : Matrix.SpecialLinearGroup
        (Fin (Module.finrank F (LinearMap.range e.mulVecLin))) F →* ↥(pslBlock B e) :=
      { toFun := fun g => ⟨slgHom g, hmemP g⟩
        map_one' := Subtype.ext (map_one slgHom)
        map_mul' := fun g h => Subtype.ext (map_mul slgHom g h) }
    refine ⟨φ, ?_⟩
    intro g h hgh
    have h1 : slgHom g = slgHom h := congrArg Subtype.val hgh
    have h2 : A g = A h := Units.ext
      (congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) K =>
        (x : Matrix (Fin n) (Fin n) K)) h1)
    exact hIo (hψinj h2)

end CFSG.StandardType
