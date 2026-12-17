module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.Defs
public import CFSG.HardMathSupport.Timmesfeld.Torality.FamilyBruhat

namespace CFSG.StandardType
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.Torality
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem mapsTo_familyKernel_aux
    {τ : Tag} {L : Type} [Field L] {ι : Type}
    {a : ι → Fin τ.rank → Lˣ} (D : LangDatum τ L) {ρ : Equiv.Perm (Fin τ.rank → ℤ)}
    (hρ : FrobRootMap D ρ) (ha : ∀ i, rootDiagUnit τ (a i) ∈ D.torus) :
    Set.MapsTo ρ (familyKernel a) (familyKernel a) := by
  intro γ hγ
  refine ⟨(hρ.isRoot_iff γ).2 hγ.1, fun i => ?_⟩
  rw [hρ.rootChar_eq (a i) (ha i) γ hγ.1, hγ.2 i, one_pow]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.HardMathSupport.Timmesfeld.Torality
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem famKernel_step_mem_rootSpan
    {τ : Tag} {L : Type} [Field L] {D : LangDatum τ L}
    {ρ : Equiv.Perm (Fin τ.rank → ℤ)} (hρ : FrobRootMap D ρ) {ι : Type}
    {a : ι → Fin τ.rank → Lˣ} (hρΨ : Set.MapsTo ρ (familyKernel a) (familyKernel a)) :
    (rootSpan τ L (familyKernel a)).map D.step ≤ rootSpan τ L (familyKernel a) := by
  have hmap : (rootSpan τ L (familyKernel a)).map D.step =
      rootSpan τ L (ρ '' familyKernel a) := by
    simp only [rootSpan, Subgroup.map_iSup]
    rw [iSup_image]
    exact iSup_congr fun γ => iSup_congr fun hγ => hρ.map_rootSubgroup γ hγ.1
  rw [hmap]
  exact rootSpan_mono hρΨ.image_subset

end CFSG.StandardType
