module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic

namespace CFSG.Quasithin.Vol2.Ch10Reselect

public theorem isCyclic_ringAut (K : Type*) [Field K] [Finite K] : IsCyclic (RingAut K) := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hpchar, n, hp, _hcard⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := hpchar
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let e : RingAut K ≃* (K ≃ₐ[ZMod p] K) := {
    toFun := fun sigma =>
      AlgEquiv.ofCommutes (e := sigma) (by
        intro x
        have h :
            (sigma.toRingHom.comp (algebraMap (ZMod p) K) : ZMod p →+* K) =
              algebraMap (ZMod p) K := RingHom.ext_zmod _ _
        exact DFunLike.congr_fun h x)
    invFun := fun sigma => sigma.toRingEquiv
    left_inv := by intro sigma; ext x; rfl
    right_inv := by intro sigma; ext x; rfl
    map_mul' := by intro sigma tau; ext x; rfl }
  exact e.isCyclic.mpr inferInstance

end CFSG.Quasithin.Vol2.Ch10Reselect
