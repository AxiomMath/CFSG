module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Subgroup.Map

public noncomputable section

namespace CFSG.Blueprint.NativeSporadic

theorem unit_seed_closure_eq_ofUnits {M : Type*} [Monoid M] [Finite M] (a b : Mˣ) :
    Submonoid.closure ({(a : M), (b : M)} : Set M) =
      (Subgroup.closure ({a, b} : Set Mˣ)).ofUnits := by
  rw [Subgroup.ofUnits, Subgroup.closure_toSubmonoid_of_finite,
    MonoidHom.map_mclosure]
  simp

@[expose] def unitSeedEquiv {M : Type*} [Monoid M] [Finite M] (a b : Mˣ) :
    (Submonoid.closure ({(a : M), (b : M)} : Set M))ˣ ≃*
      Subgroup.closure ({a, b} : Set Mˣ) :=
  (Submonoid.unitsEquivUnitsType _).symm.trans
    (MulEquiv.subgroupCongr (by
      rw [unit_seed_closure_eq_ofUnits, Subgroup.units_ofUnits_eq]))

theorem unitSeedEquiv_val {M : Type*} [Monoid M] [Finite M] (a b : Mˣ)
    (u : (Submonoid.closure ({(a : M), (b : M)} : Set M))ˣ) :
    ((unitSeedEquiv a b u : Mˣ) : M) = u.val.val := rfl

@[expose] def matrixSeedEquiv (p d : ℕ) [Fact p.Prime] (_hd : 1 ≤ d)
    (A B : Matrix (Fin d) (Fin d) (ZMod p)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (Submonoid.closure ({A, B} : Set (Matrix (Fin d) (Fin d) (ZMod p))))ˣ ≃*
      Subgroup.closure
        ({Matrix.GeneralLinearGroup.mkOfDetNeZero A hA,
          Matrix.GeneralLinearGroup.mkOfDetNeZero B hB} :
            Set (Matrix.GeneralLinearGroup (Fin d) (ZMod p))) :=
  unitSeedEquiv (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero B hB)

theorem matrixSeedEquiv_val (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (A B : Matrix (Fin d) (Fin d) (ZMod p)) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (u : (Submonoid.closure ({A, B} : Set (Matrix (Fin d) (Fin d) (ZMod p))))ˣ) :
    ((matrixSeedEquiv p d hd A B hA hB u :
      Matrix.GeneralLinearGroup (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)) =
        u.val.val := rfl

end CFSG.Blueprint.NativeSporadic

end

namespace CFSG

public theorem det_GL {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (ZMod 2)) :
    (g : Matrix ι ι (ZMod 2)).det = 1 := by
  have h : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
  have := congrArg Units.val (h (Matrix.GeneralLinearGroup.det g))
  simpa using this

end CFSG

namespace CFSG.Quasithin.S153G93D.CovL42

public theorem det_eq_one_of_unit (M : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) :
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)).det = 1 := by
  have hu : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact hu _

end CFSG.Quasithin.S153G93D.CovL42

namespace CertificateChecks.KernelSporSch.HS72

public theorem fact_eq {n p k m : Nat} (hp : p.Prime) (hn : n = p ^ k * m) (hm : ¬ p ∣ m) :
    n.factorization p = k := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [hn, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, add_apply,
    Nat.factorization_pow, smul_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hm]
  simp

end CertificateChecks.KernelSporSch.HS72

namespace CFSG
open scoped MatrixGroups
open Matrix
variable {n : ℕ}

public theorem detOne_of_mul_eq_one {M M' : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : M * M' = 1) : M.det = 1 := by
  have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
  exact key _ M'.det (by rw [← Matrix.det_mul, h, Matrix.det_one])

end CFSG

namespace CFSG.Quasithin.MS93.S6B
open Matrix

public theorem gl_ext {ι : Type} [Fintype ι] [DecidableEq ι] {A B : GL ι (ZMod 2)}
    (h : ∀ v : ι → ZMod 2, (A : Matrix ι ι (ZMod 2)) *ᵥ v = (B : Matrix ι ι (ZMod 2)) *ᵥ v) :
    A = B :=
  Units.ext (Matrix.ext_iff_mulVec.mpr h)

end CFSG.Quasithin.MS93.S6B

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10P4F
open Matrix
variable {n : ℕ}

public theorem ext_mulVec {g h : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)}
    (hgh : ∀ x, (g : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x =
      (h : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x) : g = h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have := congrFun (hgh (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

end CFSG.Quasithin.Vol2.Ch10.SecC.C10P4F

namespace CFSG.Sporadic.J4Schreier

public theorem add_self_vec (w : Fin 112 → ZMod 2) : w + w = 0 := by
  funext i
  rw [Pi.add_apply, Pi.zero_apply]
  generalize w i = c
  revert c
  decide

end CFSG.Sporadic.J4Schreier
