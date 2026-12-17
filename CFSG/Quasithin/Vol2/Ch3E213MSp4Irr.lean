module

public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpOuter

public section

namespace CFSG.Quasithin.Ch3E213M

open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
  (antiSp glMat minorJ uElt uMat_zero antiSp_ext uElt_mul uElt_inv antiUnipotentCenter)

variable {k : Type} [Field k]

@[expose] def natAct (g : antiSp k) (v : Fin 4 → k) : Fin 4 → k :=
  (glMat (g : GL (Fin 4) k)).mulVec v

theorem natAct_one (v : Fin 4 → k) : natAct (1 : antiSp k) v = v := by
  simp [natAct]

theorem natAct_mul (g h : antiSp k) (v : Fin 4 → k) :
    natAct (g * h) v = natAct g (natAct h v) := by
  simp [natAct, Matrix.mulVec_mulVec]

@[expose] def natLin (g : antiSp k) : (Fin 4 → k) →ₗ[k] (Fin 4 → k) :=
  Matrix.toLin' (glMat (g : GL (Fin 4) k))

@[expose] def IsIrreducibleSp4 (X : Subgroup (antiSp k)) : Prop :=
  ∀ W : Submodule k (Fin 4 → k), (∀ g ∈ X, ∀ w ∈ W, natAct g w ∈ W) → W = ⊥ ∨ W = ⊤

@[expose] def commSpace (g : antiSp k) : Submodule k (Fin 4 → k) :=
  LinearMap.range (Matrix.toLin' (glMat (g : GL (Fin 4) k) - 1))

@[expose] def IsTransvection (g : antiSp k) : Prop :=
  g ≠ 1 ∧ Module.finrank k (commSpace g) = 1

@[expose] def spBil : LinearMap.BilinForm k (Fin 4 → k) :=
  Matrix.toBilin' (minorJ k)

section CharTwo

variable [CharP k 2]

@[expose] def zLine (α β : k) : Subgroup (antiSp k) where
  carrier := {g | ∃ t : k, g = uElt 0 (t * β) (t * α) 0}
  mul_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    exact ⟨t + s, by rw [uElt_mul]; congr 1 <;> ring⟩
  one_mem' := ⟨0, by rw [zero_mul, zero_mul]; exact antiSp_ext uMat_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, by rw [uElt_inv]; congr 1; ring⟩

@[expose] def SpansCenter (W : Subgroup (antiSp k)) : Prop :=
  ∀ α β : k, (α ≠ 0 ∨ β ≠ 0) → ¬ W ≤ zLine α β

end CharTwo

@[expose] def IsOppStd (g : antiSp k) : Prop :=
  glMat (g : GL (Fin 4) k) 3 0 ≠ 0 ∧
    glMat (g : GL (Fin 4) k) 2 0 * glMat (g : GL (Fin 4) k) 3 1 -
      glMat (g : GL (Fin 4) k) 2 1 * glMat (g : GL (Fin 4) k) 3 0 ≠ 0

@[expose] def IrrStatement : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] (W : Subgroup (antiSp k)) (g : antiSp k),
    W ≤ antiUnipotentCenter k → SpansCenter W → IsOppStd g →
    IsIrreducibleSp4 (W ⊔ W.map (MulAut.conj g).toMonoidHom)

end CFSG.Quasithin.Ch3E213M

end

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem act_smul (g : antiSp k) (r : k) (v : Fin 4 → k) : natAct g (r • v) = r • natAct g v :=
  Matrix.mulVec_smul _ _ _

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem bil_act (g : antiSp k) (x y : Fin 4 → k) :
    spBil (natAct g x) (natAct g y) = spBil x y := by
  have hJ : (glMat (g : GL (Fin 4) k)).transpose * minorJ k * glMat (g : GL (Fin 4) k) =
      minorJ k := mem_antiSp.mp g.2
  simp only [spBil, natAct, Matrix.toBilin'_apply']
  rw [← Matrix.vecMul_transpose _ x, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hJ]

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem act_act_inv (g : antiSp k) (x : Fin 4 → k) : natAct g (natAct g⁻¹ x) = x := by
  rw [← natAct_mul, mul_inv_cancel, natAct_one]

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem bil_apply (x y : Fin 4 → k) :
    spBil x y = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 :=
  minorForm_apply x y

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem act_add (g : antiSp k) (u v : Fin 4 → k) : natAct g (u + v) = natAct g u + natAct g v :=
  Matrix.mulVec_add _ _ _

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem act_single_apply (g : antiSp k) (i j : Fin 4) :
    natAct g (Pi.single j 1) i = glMat (g : GL (Fin 4) k) i j := by
  simp [natAct]

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k]

public theorem act_inv_act (g : antiSp k) (x : Fin 4 → k) : natAct g⁻¹ (natAct g x) = x := by
  rw [← natAct_mul, inv_mul_cancel, natAct_one]

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain (antiSp glMat minorJ minorJ_apply uElt uMat glMat_uElt antiSp_ext)
variable {k : Type} [Field k]

public theorem natLin_apply (g : antiSp k) (v : Fin 4 → k) : natLin g v = natAct g v :=
  Matrix.mulVecLin_apply _ _

end CFSG.Quasithin.Ch3E213M

namespace CFSG.Quasithin.Ch3E213M
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain (antiSp glMat minorJ mem_antiSp uElt)
variable {k : Type} [Field k]

public theorem natAct_sub (g : antiSp k) (u v : Fin 4 → k) :
    natAct g (u - v) = natAct g u - natAct g v :=
  Matrix.mulVec_sub _ _ _

end CFSG.Quasithin.Ch3E213M

namespace CFSG.Quasithin.Ch3E213M.G41
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {k : Type} [Field k] [CharP k 2]

public theorem bil_self (x : Fin 4 → k) : spBil x x = 0 :=
  minorForm_isAlt x

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
variable {k : Type} [Field k]

public theorem bil_symm (x y : Fin 4 → k) : spBil x y = spBil y x := by
  rw [bil_apply, bil_apply]
  ring

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
variable {k : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
public theorem bil_single (x : Fin 4 → k) (i : Fin 4) : spBil x (Pi.single i 1) = x (Fin.rev i) := by
  fin_cases i <;> simp [bil_apply, Fin.rev]

end CFSG.Quasithin.Ch3E213M.G41

namespace CFSG.Quasithin.Ch3E213M.G41
variable {k : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
public theorem bil_isRefl : (spBil : LinearMap.BilinForm k (Fin 4 → k)).IsRefl := fun x y h => by
  rw [bil_symm]
  exact h

end CFSG.Quasithin.Ch3E213M.G41
