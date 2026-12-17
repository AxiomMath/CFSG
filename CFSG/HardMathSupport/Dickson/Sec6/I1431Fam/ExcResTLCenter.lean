module

public import CFSG.RankThree.Chevalley.SteinbergBIRootSL2Tools
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LieType.Chevalley.SignKernelSimpleWeyl
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public noncomputable section

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431

open CFSG.Open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.RankThree.Chevalley

set_option linter.unusedSectionVars false


@[expose] def excTLElt {τ : Tag} {K : Type} [Field K] {M : Type*} [CommGroup M]
    {χ : Multiplicative (Fin τ.rank → ℤ) →* M} {i : KernelComponent χ}
    {α : Fin τ.rank → ℤ} (hα : α ∈ componentRoots χ i) (c : K) : ↥(componentRootSpan K χ i) :=
  ⟨pinnedX τ K α c, pinnedX_mem_rootSpan hα c⟩

theorem excTLElt_coe {τ : Tag} {K : Type} [Field K] {M : Type*} [CommGroup M]
    {χ : Multiplicative (Fin τ.rank → ℤ) →* M} {i : KernelComponent χ}
    {α : Fin τ.rank → ℤ} (hα : α ∈ componentRoots χ i) (c : K) :
    ((excTLElt hα c : ↥(componentRootSpan K χ i)) : (Module.End K (RootModule τ K))ˣ) =
      pinnedX τ K α c := rfl

@[expose] def excTLHom {τ : Tag} {K : Type} [Field K] {M : Type*} [CommGroup M]
    {χ : Multiplicative (Fin τ.rank → ℤ) →* M} {i : KernelComponent χ}
    {α : Fin τ.rank → ℤ} (hα : α ∈ componentRoots χ i) :
    Multiplicative K →* ↥(componentRootSpan K χ i) :=
  MonoidHom.mk' (fun s => excTLElt hα (Multiplicative.toAdd s)) fun a b =>
    Subtype.ext (by
      change pinnedX τ K α (Multiplicative.toAdd (a * b)) = _
      rw [toAdd_mul, pinnedX_add]
      rfl)

theorem excTLHom_coe {τ : Tag} {K : Type} [Field K] {M : Type*} [CommGroup M]
    {χ : Multiplicative (Fin τ.rank → ℤ) →* M} {i : KernelComponent χ}
    {α : Fin τ.rank → ℤ} (hα : α ∈ componentRoots χ i) (s : Multiplicative K) :
    excTLHom hα s = excTLElt hα (Multiplicative.toAdd s) := rfl

theorem excTL_elt_not_central {τ : Tag} {K : Type} [Field K] {M : Type*} [CommGroup M]
    {χ : Multiplicative (Fin τ.rank → ℤ) →* M} {i : KernelComponent χ}
    {β : Fin τ.rank → ℤ} (hβ : β ∈ componentRoots χ i) (hnβ : -β ∈ componentRoots χ i) {u : K}
    (hu : u ≠ 0) : excTLElt hβ u ∉ Subgroup.center ↥(componentRootSpan K χ i) := by
  intro hcen
  obtain ⟨ε, hε⟩ := excTL_not_comm_negRoot (K := K) ((isRootComponent_componentRoots i).isRoot β hβ) hu
  exact hε (congrArg Subtype.val (Subgroup.mem_center_iff.1 hcen (excTLElt hnβ ε)))

end CFSG.HardMathSupport.Dickson.Sec6.I1431
