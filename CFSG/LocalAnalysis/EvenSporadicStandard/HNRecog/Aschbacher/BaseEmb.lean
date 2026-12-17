module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Aschbacher.A5WrTwoFacts
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.HNRecog

open Subgroup

def A5WrTwo.baseEmb : alternatingGroup (Fin 5) × alternatingGroup (Fin 5) →* A5WrTwo where
  toFun p := ⟨fun i => if i = 1 then p.1 else p.2, 1⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext i
      by_cases h : i = 1 <;> simp [h]
    · rfl
  map_mul' := by
    intro p q
    apply RegularWreathProduct.ext
    · funext i
      by_cases h : i = 1 <;> simp [h]
    · simp [RegularWreathProduct.mul_def]

theorem A5WrTwo.baseEmb_injective : Function.Injective A5WrTwo.baseEmb := by
  intro p q h
  have h1 : p.1 = q.1 := by
    simpa [A5WrTwo.baseEmb] using congrArg (fun g : A5WrTwo => g.left 1) h
  have h2 : p.2 = q.2 := by
    simpa [A5WrTwo.baseEmb, ofAdd_one_ne_one] using
      congrArg (fun g : A5WrTwo => g.left (Multiplicative.ofAdd 1)) h
  exact Prod.ext h1 h2

theorem A5WrTwo.range_baseEmb : A5WrTwo.baseEmb.range = commutator A5WrTwo := by
  rw [A5WrTwo.commutator_eq_ker]
  apply le_antisymm
  · rintro g ⟨p, rfl⟩
    exact MonoidHom.mem_ker.mpr rfl
  · intro g hg
    have hgright : g.right = 1 := hg
    refine MonoidHom.mem_range.mpr
      ⟨(g.left 1, g.left (Multiplicative.ofAdd 1)), ?_⟩
    apply RegularWreathProduct.ext
    · change (fun i => if i = 1 then g.left 1 else g.left (Multiplicative.ofAdd 1)) =
        g.left
      funext q
      rcases zmodTwo_cases q with rfl | rfl <;> simp
    · change (1 : Multiplicative (ZMod 2)) = g.right
      rw [hgright]

theorem A5WrTwo.swap_mul_baseEmb_mul_inv (x y : alternatingGroup (Fin 5)) :
    (⟨1, Multiplicative.ofAdd 1⟩ : A5WrTwo) * A5WrTwo.baseEmb (x, y) *
      (⟨1, Multiplicative.ofAdd 1⟩ : A5WrTwo)⁻¹ = A5WrTwo.baseEmb (y, x) := by
  have hσ2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) *
      (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by decide
  have hσinv : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))⁻¹ =
      Multiplicative.ofAdd 1 := inv_eq_of_mul_eq_one_right hσ2
  apply RegularWreathProduct.ext
  · funext q
    rcases zmodTwo_cases q with rfl | rfl <;>
      simp [A5WrTwo.baseEmb, RegularWreathProduct.mul_def, hσ2, hσinv]
  · simp [A5WrTwo.baseEmb, RegularWreathProduct.mul_def, hσ2, hσinv]

end CFSG.EvenSporadicStandard.HNRecog

end

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.CSide.gsb_baseEmb_right (p : alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :
    (A5WrTwo.baseEmb p).right = 1 := by
  have hmem : A5WrTwo.baseEmb p ∈ A5WrTwo.baseEmb.range := MonoidHom.mem_range.mpr ⟨p, rfl⟩
  rw [A5WrTwo.range_baseEmb, A5WrTwo.commutator_eq_ker] at hmem
  exact hmem

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem baseEmb_conj (p q : alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :
    A5WrTwo.baseEmb p * A5WrTwo.baseEmb q * (A5WrTwo.baseEmb p)⁻¹ =
      A5WrTwo.baseEmb (p * q * p⁻¹) := by
  rw [← map_mul, ← map_inv, ← map_mul]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.CSide.cSideShape_baseEmb_right (p q : alternatingGroup (Fin 5)) :
    (A5WrTwo.baseEmb (p, q)).right = 1 := by
  have hmem : A5WrTwo.baseEmb (p, q) ∈
      (RegularWreathProduct.rightHom : A5WrTwo →* Multiplicative (ZMod 2)).ker := by
    rw [← A5WrTwo.commutator_eq_ker, ← A5WrTwo.range_baseEmb]
    exact MonoidHom.mem_range.mpr ⟨(p, q), rfl⟩
  exact hmem

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem baseEmb_pair_pow (a b : alternatingGroup (Fin 5)) (n : ℕ) :
    (A5WrTwo.baseEmb (a, b)) ^ n = A5WrTwo.baseEmb (a ^ n, b ^ n) := by
  rw [← A5WrTwo.baseEmb.map_pow,
    show (a, b) ^ n = (a ^ n, b ^ n) from
      Prod.ext (map_pow (MonoidHom.fst _ _) (a, b) n)
        (map_pow (MonoidHom.snd _ _) (a, b) n)]

end CFSG.EvenSporadicStandard.HNRecog.Section3
