module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.RingNF
import CFSG.Mathlib.Data.ZMod.Defs

public section

namespace CFSG.ClassicalInvolution.Q3.AE

@[ext] structure Wr (n : ℕ) where
  vec : Fin n → ZMod 2
  perm : Equiv.Perm (Fin n)

namespace Wr

variable {n : ℕ}

instance : DecidableEq (Wr n) := fun a b =>
  decidable_of_iff (a.vec = b.vec ∧ a.perm = b.perm) (Wr.ext_iff (x := a) (y := b)).symm

instance : Mul (Wr n) := ⟨fun a b => ⟨fun i => a.vec i + b.vec (a.perm.symm i), a.perm * b.perm⟩⟩

instance : One (Wr n) := ⟨⟨0, 1⟩⟩

instance : Inv (Wr n) := ⟨fun a => ⟨fun i => a.vec (a.perm i), a.perm⁻¹⟩⟩

theorem mul_vec (a b : Wr n) (i : Fin n) : (a * b).vec i = a.vec i + b.vec (a.perm.symm i) := rfl

theorem mul_perm (a b : Wr n) : (a * b).perm = a.perm * b.perm := rfl

theorem one_vec : (1 : Wr n).vec = 0 := rfl

theorem one_perm : (1 : Wr n).perm = 1 := rfl

theorem inv_vec (a : Wr n) (i : Fin n) : (a⁻¹).vec i = a.vec (a.perm i) := rfl

theorem inv_perm (a : Wr n) : (a⁻¹).perm = a.perm⁻¹ := rfl

instance : Group (Wr n) where
  mul_assoc a b c := by
    refine Wr.ext (funext fun i => ?_) ?_
    · simp only [mul_vec, mul_perm, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      ring
    · simp only [mul_perm, mul_assoc]
  one_mul a := by
    refine Wr.ext (funext fun i => ?_) ?_
    · simp only [mul_vec, one_vec, one_perm, Pi.zero_apply, zero_add]
      rfl
    · simp [mul_perm, one_perm]
  mul_one a := by
    refine Wr.ext (funext fun i => ?_) ?_
    · simp [mul_vec, one_vec]
    · simp [mul_perm, one_perm]
  inv_mul_cancel a := by
    refine Wr.ext (funext fun i => ?_) ?_
    · simp only [mul_vec, inv_vec, inv_perm, one_vec]
      simp [Equiv.Perm.inv_def, zmod2_add_self]
    · simp [mul_perm, inv_perm, one_perm]

instance : Fintype (Wr n) :=
  Fintype.ofEquiv ((Fin n → ZMod 2) × Equiv.Perm (Fin n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.vec, a.perm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[expose] def ofVec (v : Fin n → ZMod 2) : Wr n := ⟨v, 1⟩

@[expose] def ofPerm (σ : Equiv.Perm (Fin n)) : Wr n := ⟨0, σ⟩

@[expose] def wsum (a : Wr n) : ZMod 2 := ∑ i, a.vec i

@[expose] def allOnes (n : ℕ) : Wr n := ⟨fun _ => 1, 1⟩

theorem allOnes_comm (a : Wr n) : allOnes n * a = a * allOnes n := by
  refine Wr.ext (funext fun i => ?_) ?_
  · show (1 : ZMod 2) + a.vec ((1 : Equiv.Perm (Fin n)).symm i) = a.vec i + 1
    rw [add_comm]
    rfl
  · simp [mul_perm, allOnes]

end Wr

end CFSG.ClassicalInvolution.Q3.AE

end

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf10
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {n : ℕ}

public theorem _root_.CFSG.ClassicalInvolution.Q3.TL4.ofVec_mul_self (u : Fin n → ZMod 2) : ofVec u * ofVec u = 1 := by
  refine Wr.ext (funext fun x => ?_) ?_
  · show u x + u ((1 : Equiv.Perm (Fin n)).symm x) = 0
    exact zmod2_add_self _
  · rfl

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf10

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open AE

public theorem wr_ofPerm_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    Wr.ofPerm σ * Wr.ofVec v * (Wr.ofPerm σ)⁻¹ = Wr.ofVec (fun i => v (σ.symm i)) := by
  refine Wr.ext (funext fun i => ?_) ?_
  · show (0 + v (σ.symm i)) + 0 = v (σ.symm i)
    simp
  · show σ * 1 * σ⁻¹ = 1
    simp

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf10
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {n : ℕ}

public theorem conj_ofVec (a : Wr n) (u : Fin n → ZMod 2) :
    a * ofVec u * a⁻¹ = ofVec (fun x => u (a.perm.symm x)) := by
  refine Wr.ext (funext fun x => ?_) ?_
  · show (a.vec x + u (a.perm.symm x)) + a.vec (a.perm (a.perm.symm x)) = u (a.perm.symm x)
    rw [Equiv.apply_symm_apply]
    have := zmod2_add_self (a.vec x)
    calc (a.vec x + u (a.perm.symm x)) + a.vec x
        = (a.vec x + a.vec x) + u (a.perm.symm x) := by ring
      _ = _ := by rw [this, zero_add]
  · show a.perm * 1 * a.perm⁻¹ = 1
    simp

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf10

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {n : ℕ}

public theorem ofVec_comm (v w : Fin n → ZMod 2) : ofVec v * ofVec w = ofVec w * ofVec v := by
  refine Wr.ext (funext fun i => ?_) rfl
  show v i + w ((1 : Equiv.Perm (Fin n)).symm i) = w i + v ((1 : Equiv.Perm (Fin n)).symm i)
  exact add_comm _ _

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf

namespace CFSG.ClassicalInvolution.Q3.AE
open Wr
variable {n : ℕ}

public theorem ofVec_inv (v : Fin n → ZMod 2) : (ofVec v)⁻¹ = ofVec v := by
  refine Wr.ext (funext fun i => ?_) ?_
  · rfl
  · show (1 : Equiv.Perm (Fin n))⁻¹ = 1
    rw [inv_one]

end CFSG.ClassicalInvolution.Q3.AE

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.A6S.CertB
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {n : ℕ}

public theorem eq_ofVec_mul_ofPerm (a : Wr n) : a = ofVec a.vec * ofPerm a.perm := by
  refine Wr.ext (funext fun i => ?_) (one_mul a.perm).symm
  show a.vec i = a.vec i + 0
  rw [add_zero]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.A6S.CertB

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.Z6M
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.AE8End.Chart.ae8b2_ofVec_inv (v : Fin 6 → ZMod 2) : (ofVec v)⁻¹ = ofVec v :=
  Wr.ext (funext fun _ => rfl) inv_one

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.Z6M

namespace CFSG.ClassicalInvolution.Q3.AE
open Wr
variable {n : ℕ}

public theorem _root_.CFSG.ClassicalInvolution.Q3.TL4.Mdl117.ofVec_mul_ofPerm (a : Wr n) : ofVec a.vec * ofPerm a.perm = a := by
  refine Wr.ext (funext fun i => ?_) ?_
  · show a.vec i + (0 : ZMod 2) = a.vec i
    rw [add_zero]
  · show (1 : Equiv.Perm (Fin n)) * a.perm = a.perm
    rw [one_mul]

end CFSG.ClassicalInvolution.Q3.AE
