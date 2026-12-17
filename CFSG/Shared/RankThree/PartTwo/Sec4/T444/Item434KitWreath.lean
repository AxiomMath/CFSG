module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434KitWreath
import CFSG.RankThree.PartTwo.Sec11.Wreath

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.RankThree.PartTwo.Sec4.Item434Kit

public theorem vecElt_tau {H : Type} [Group H] (τ : Multiplicative (Fin 3 → ZMod 3) →* H)
    (v : Fin 3 → ZMod 3) :
    vecElt (fun i => τ (Multiplicative.ofAdd (Pi.single i 1))) v = τ (Multiplicative.ofAdd v) := by
  have e : ∀ (i : Fin 3) (n : ℕ), τ (Multiplicative.ofAdd (Pi.single i 1)) ^ n =
      τ (Multiplicative.ofAdd (n • (Pi.single i 1 : Fin 3 → ZMod 3))) := by
    intro i n
    rw [ofAdd_nsmul, map_pow]
  simp only [vecElt]
  rw [e, e, e, ← map_mul, ← map_mul]
  congr 1
  apply Multiplicative.toAdd.injective
  simpa only [toAdd_mul, toAdd_ofAdd] using vec_sum v

end CFSG.RankThree.PartTwo.Sec4.RonanK432
