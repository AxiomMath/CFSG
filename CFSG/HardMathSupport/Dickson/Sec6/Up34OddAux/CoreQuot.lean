module

public import CFSG.HardMathSupport.Dickson.Sec6.Up34OddAux.Component
public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.CentralQuotient
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Open.Defs

public section

namespace CFSG.HardMathSupport.Dickson.Sec6

open CFSG.Open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.UniquenessMaximal
open scoped commutatorElement

section Helpers

variable {X T : Type*} [Group X] [Group T]

end Helpers

variable {X T : Type} [Group X] [Group T] [Finite X] [Finite T]

omit [Finite X] in
theorem noL34Layer_of_centralQuotient (π : X →* T) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center X) (α : MulAut X) (β : MulAut T)
    (hαβ : ∀ x, π (α x) = β (π x)) {ι : Type*} (F : ι → Subgroup X)
    (hFα : ∀ i, F i ≤ fixSubgroup α)
    (hFn : ∀ i, ∀ c ∈ fixSubgroup α, ∀ g ∈ F i, c * g * c⁻¹ ∈ F i)
    (hFq : ∀ i, CFSG.IsQuasisimple (F i)) {Q : Type*} [Group Q] [Group.IsSolvable Q]
    (ψ : ↥(fixSubgroup α) →* Q) (hψ : ∀ x : ↥(fixSubgroup α), ψ x = 1 → (x : X) ∈ ⨆ i, F i)
    (hno : ∀ i, ¬ IsLThreeFour (↥(F i) ⧸ Subgroup.center ↥(F i))) : NoL34Layer β := by
  have hPIL : PerfectInLayer β :=
    perfectInLayer_of_centralQuotient π hπ hker α β hαβ F hFα hFn hFq ψ hψ
  intro I hI hT
  obtain ⟨hcomp, hIT⟩ := exists_component_of_isLThreeFour hPIL hI hT
  have hIM : I ≤ (⨆ i, F i).map π :=
    perfect_le_map_iSup_of_centralQuotient π hπ hker α β hαβ F hFα hFn ψ hψ hI.1
      (glaPComponent_perfect hI)
  have hNC : (fixSubgroup α).map π ≤ fixSubgroup β := map_fixSubgroup_le π hker α β hαβ
  have hNn : (((fixSubgroup α).map π).subgroupOf (fixSubgroup β)).Normal :=
    normal_map_fixSubgroup π hker α β hαβ hπ
  have hGcomp : ∀ i, IsComponentOf ((F i).map π) (fixSubgroup β) := by
    intro i
    have hq : CFSG.IsQuasisimple ((F i).map π) :=
      CFSG.LocalCores.isQuasisimple_map (hFq i) π (Lemma27Ns.I1433.not_le_ker_of_isQuasisimple_aux π hker (hFq i))
    have : (((F i).map π).subgroupOf ((fixSubgroup α).map π)).Normal :=
      normal_map_subgroupOf_map_c2 π (hFn i)
    exact isComponentOf_of_normal_normal (Subgroup.map_mono (hFα i)) hNC inferInstance hNn hq
  have hIq : CFSG.Open.IsQuasisimple ↥I := hcomp.2.2
  have hex : ∃ i, (F i).map π ≤ I := by
    by_contra hcon
    push Not at hcon
    have hcomm : ∀ i, ⁅(F i).map π, I⁆ = ⊥ := fun i =>
      (b3Lie_comp_le_or_comm (hGcomp i) hI.1 hI.2.1).resolve_left (hcon i)
    have hMcI : (⨆ i, (F i).map π) ≤ Subgroup.centralizer (I : Set T) :=
      iSup_le fun i => Subgroup.commutator_eq_bot_iff_le_centralizer.1 (hcomm i)
    have hIcI : I ≤ Subgroup.centralizer (I : Set T) := by
      refine le_trans ?_ hMcI
      rw [← Subgroup.map_iSup]
      exact hIM
    have hab : ∀ a ∈ I, ∀ b ∈ I, a * b = b * a := fun a ha b hb =>
      (Subgroup.mem_centralizer_iff.1 (hIcI hb)) a ha
    obtain ⟨-, -, a, b, hab'⟩ := Quasithin.E2.isQuasisimple_of_open hIq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    refine hab' ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext (hab a a.2 b b.2)
  obtain ⟨i, hiI⟩ := hex
  have hGsn : IsSubnormal ((F i).map π) I :=
    Quasithin.A3.subnormal_of_le_of_le (hGcomp i).2.1 hiI hI.1
  have hGq : CFSG.Open.IsQuasisimple ↥((F i).map π) := (hGcomp i).2.2
  have hGp : ⁅(F i).map π, (F i).map π⁆ = (F i).map π := Subgroup.isPerfect_iff.1 ⟨hGq.1⟩
  have hGne : (F i).map π ≠ ⊥ := by
    have := CFSG.LocalCores.isQuasisimple_nontrivial (Quasithin.E2.isQuasisimple_of_open hGq)
    exact (Subgroup.nontrivial_iff_ne_bot _).1 this
  have hGeq : (F i).map π = I :=
    Lemma510Ns.eq_of_isSubnormal_of_quasisimple hIq hGsn hGp hGne
  subst hGeq
  let φ : ↥(F i) →* ↥((F i).map π) := π.subgroupMap (F i)
  have hφ : Function.Surjective φ := π.subgroupMap_surjective (F i)
  have hkc : φ.ker ≤ Subgroup.center ↥(F i) := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hπx : π (x : X) = 1 := by simpa [φ] using congrArg Subtype.val hx
    have hxz : (x : X) ∈ Subgroup.center X := hker hπx
    rw [Subgroup.mem_center_iff] at hxz ⊢
    intro g
    exact Subtype.ext (hxz g)
  obtain ⟨e⟩ := CFSG.Goldschmidt.G37.nonempty_centerQuotientEquiv (hFq i).1 φ hφ hkc
  exact hno i (I28_8.isLThreeFour_of_equiv e.symm hIT)

end CFSG.HardMathSupport.Dickson.Sec6
