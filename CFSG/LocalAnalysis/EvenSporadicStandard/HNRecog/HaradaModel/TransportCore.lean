module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.HarHCore

public section

namespace CFSG.EvenSporadicStandard.HNRecog.HaradaModel

open Subgroup CFSG.EvenSporadicStandard.TwoHS

variable {H K : Type} [Group H] [Group K]

theorem harCoreData_of_mulEquiv (e : H ≃* K) {a z : H} {S E T T' W0 : Subgroup H}
    (h : HarCoreData a z S E T T' W0) :
    HarCoreData (e a) (e z) (S.map e.toMonoidHom) (E.map e.toMonoidHom) (T.map e.toMonoidHom)
      (T'.map e.toMonoidHom) (W0.map e.toMonoidHom) := by
  refine harCoreData_map e.toMonoidHom e.injective rfl h ?_
  intro x hx hxT
  obtain ⟨y, rfl⟩ := e.surjective x
  refine Subgroup.mem_map_of_mem e.toMonoidHom (h.cent_le y ?_ ?_)
  · apply e.injective
    rw [map_mul, map_mul]
    exact hx
  · intro w hw
    apply e.injective
    rw [map_mul, map_mul]
    exact hxT (e.toMonoidHom w) (Subgroup.mem_map_of_mem e.toMonoidHom hw)

theorem isElemAbelian_comap_mulEquiv (e : H ≃* K) {B : Subgroup K}
    (h : CFSG.Open.IsElemAbelian 2 B) : CFSG.Open.IsElemAbelian 2 (B.comap e.toMonoidHom) := by
  obtain ⟨hcomm, hpow⟩ := h
  refine ⟨IsMulCommutative.of_comm (fun x y => ?_), fun x hx => ?_⟩
  · apply Subtype.ext
    apply e.injective
    change e ((x : H) * (y : H)) = e ((y : H) * (x : H))
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨e.toMonoidHom (x : H), x.2⟩
      ⟨e.toMonoidHom (y : H), y.2⟩)
  · apply e.injective
    rw [map_pow, map_one]
    exact hpow (e.toMonoidHom x) hx

end CFSG.EvenSporadicStandard.HNRecog.HaradaModel
