module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.ElementaryAbelianAction
import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.Maschke
import Mathlib.Algebra.Field.ZMod
import Mathlib.RepresentationTheory.Submodule
import TauCeti.Algebra.GroupAction.TypeTags

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
open scoped Pointwise IsMulCommutative

public theorem exists_isCompl_invariant_subgroup {p : ℕ} [Fact p.Prime] {A V : Type*} [Group A]
    [Fintype A] [Group V] [IsElementaryAbelian p V] [MulDistribMulAction A V]
    (hA : ¬ p ∣ Fintype.card A) (U : Subgroup V) (hU : ∀ a : A, ∀ g : V, g ∈ U → a • g ∈ U) :
    ∃ W : Subgroup V, IsCompl U W ∧ ∀ a : A, ∀ g : V, g ∈ W → a • g ∈ W := by
  classical
  let e : Subgroup V ≃o Submodule (ZMod p) (Additive V) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule (n := p))
  let rho := Theory.Representation.ofElementaryAbelianAction (A := A) (G := V) (p := p)
  have hUmod : ∀ a : A, ∀ v ∈ e U, rho a v ∈ e U := by
    intro a v hv
    change Additive.toMul v ∈ U at hv
    change Additive.toMul (rho a v) ∈ U
    simpa [rho] using hU a (Additive.toMul v) hv
  have hUinv : e U ∈ rho.invtSubmodule := by
    rw [Representation.mem_invtSubmodule]
    intro a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    exact hUmod a
  let Upack : rho.invtSubmodule := ⟨e U, hUinv⟩
  let instAdd : AddCommGroup rho.asModule := Representation.instAddCommGroupAsModule rho
  let : AddCommGroup rho.asModule := instAdd
  let instMod : Module (MonoidAlgebra (ZMod p) A) rho.asModule :=
    Representation.instModuleMonoidAlgebraAsModule rho
  let : Module (MonoidAlgebra (ZMod p) A) rho.asModule := instMod
  have : NeZero (Fintype.card A : ZMod p) := by
    constructor
    intro hzero
    exact hA ((ZMod.natCast_eq_zero_iff (Fintype.card A) p).1 hzero)
  let Umod : @Submodule (MonoidAlgebra (ZMod p) A) rho.asModule _
      instAdd.toAddCommMonoid instMod :=
    rho.mapSubmodule Upack
  obtain ⟨Wmod, hUWmod⟩ := @MonoidAlgebra.Submodule.exists_isCompl'
    (ZMod p) inferInstance A inferInstance inferInstance rho.asModule
      instAdd instMod inferInstance Umod
  let Wpack : rho.invtSubmodule := rho.mapSubmodule.symm Wmod
  have hcompl_pack : IsCompl Upack Wpack :=
    (rho.mapSubmodule.isCompl_iff).2 (by simpa [Umod, Wpack] using hUWmod)
  have hcompl : IsCompl (e U) (Wpack : Submodule (ZMod p) (Additive V)) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hcompl_pack ⊢
    constructor
    · simpa [Upack] using congrArg Subtype.val hcompl_pack.1
    · simpa [Upack] using congrArg Subtype.val hcompl_pack.2
  refine ⟨e.symm Wpack, ?_, ?_⟩
  · apply e.isCompl_iff.mpr
    simpa using hcompl
  · intro a g hg
    have hgmod : Additive.ofMul g ∈ (Wpack : Submodule (ZMod p) (Additive V)) := by
      simpa [e] using hg
    have hmem := (Representation.mem_invtSubmodule (ρ := rho)).1 Wpack.2 a
    have hsmul := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (rho a)).1 hmem _ hgmod
    simpa [e, rho] using hsmul

end CFSG.LocalAnalysis.RankThreeTheoremC
