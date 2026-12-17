module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG

public theorem isCyclic_ringEquiv (K : Type) [Field K] [Finite K] : IsCyclic (K ≃+* K) := by
  classical
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have hfin : Finite (ZMod (ringChar K)) := inferInstance
  let f : (K ≃ₐ[ZMod (ringChar K)] K) →* (K ≃+* K) :=
    { toFun := fun e => e.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro σ
    refine ⟨AlgEquiv.ofCommutes (e := σ) (fun x => ?_), rfl⟩
    have := RingHom.ext_zmod ((σ : K →+* K).comp (algebraMap (ZMod (ringChar K)) K))
      (algebraMap (ZMod (ringChar K)) K)
    exact congrArg (fun φ => φ x) this
  exact isCyclic_of_surjective f hsurj

end CFSG
