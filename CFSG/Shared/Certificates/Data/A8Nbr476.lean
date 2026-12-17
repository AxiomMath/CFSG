module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Certificates.Data.A8Nbr476

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_decomp {G : Type} [Group G] {Bs : Subgroup G}
    (e f : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)) :
    ∀ b : Additive ↥Bs, f b =
      vecMul (e b) (Matrix.of fun i j => f (e.symm (Pi.single i 1)) j) := by
  let : AddCommMonoid (Additive ↥Bs) :=
    { (inferInstance : AddMonoid (Additive ↥Bs)) with
      add_comm := fun x y => e.injective (by rw [map_add, map_add, add_comm]) }
  intro b
  let v : Fin 4 → ZMod 7 := e b
  let P : M4 := Matrix.of fun i j => f (e.symm (Pi.single i 1)) j
  have hb : b = ∑ i : Fin 4, (v i).val • e.symm (Pi.single i (1 : ZMod 7)) := by
    apply e.injective
    rw [map_sum]
    simp only [map_nsmul, AddEquiv.apply_symm_apply]
    change v = ∑ i : Fin 4, (v i).val • (Pi.single i (1 : ZMod 7) : Fin 4 → ZMod 7)
    trans ∑ i : Fin 4, (v i) • (Pi.single i (1 : ZMod 7) : Fin 4 → ZMod 7)
    · exact (by
        funext j
        simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ])
    · apply Finset.sum_congr rfl
      intro i _
      rw [a8g_zmod_smul_eq_nsmul]
  calc f b = f (∑ i : Fin 4, (v i).val • e.symm (Pi.single i (1 : ZMod 7))) := by rw [hb]
    _ = ∑ i : Fin 4, (v i).val • f (e.symm (Pi.single i (1 : ZMod 7))) := by
        rw [map_sum]
        simp only [map_nsmul]
    _ = ∑ i : Fin 4, (v i) • f (e.symm (Pi.single i (1 : ZMod 7))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [a8g_zmod_smul_eq_nsmul]
    _ = vecMul v P := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, Matrix.vecMul, dotProduct,
          Matrix.of_apply]

end CFSG.StandardType.A8Coord
