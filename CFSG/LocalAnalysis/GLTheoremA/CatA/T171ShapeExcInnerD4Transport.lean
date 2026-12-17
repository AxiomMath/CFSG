module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.T171ShapeExcActNorm
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphismsCongr

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T171Sh

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.HardMathSupport.Timmesfeld.LangTorus
  CFSG.LieType.AlgebraicGroups
  CFSG.ComponentClassification.OuterAutomorphisms
  CFSG.ComponentClassification.PerfectAutomorphisms
  CFSG.ComponentClassification.PerfectCentralQuotient CFSG.GroupActions
open scoped Pointwise commutatorElement

section Surjection

variable {C T : Type*} [Group C] [Group T]

theorem centerQuotientHom_mem_inner_iff_of_surjective [Group.IsPerfect C]
    (π : C →* T) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center C)
    {α : MulAut C} {γ : MulAut T} (hαγ : ∀ c, γ (π c) = π (α c)) :
    centerQuotientHom T γ ∈ inner (T ⧸ Subgroup.center T) ↔
      centerQuotientHom C α ∈ inner (C ⧸ Subgroup.center C) := by
  rw [← congr_centerQuotientHom_of_surjective π hπ hker hαγ]
  exact HardMathSupport.Dickson.Sec6.I923.congr_mem_inner_iff_of_equiv (equivalence π hπ hker) _

theorem centerQuotientHom_mem_inner_of_central_surjection [Group.IsPerfect C]
    (π : C →* T) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center C)
    {α : MulAut C} {γ : MulAut T} (hα : α ∈ inner C) (hαγ : ∀ c, γ (π c) = π (α c)) :
    centerQuotientHom T γ ∈ inner (T ⧸ Subgroup.center T) :=
  (centerQuotientHom_mem_inner_iff_of_surjective π hπ hker hαγ).2
    (centerQuotient_inner_le hα)

end Surjection

section NormTransfer


variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)
  {a : Fin τ.rank → Lˣ}

theorem centerQuotientHom_subgroupStabRestrict_mem_inner_of_norm
    (hT : rootDiagUnit τ a ∈ S.D.torus)
    (i : KernelComponent (rootCharHom a)) {s : ℕ} [NeZero s]
    (hs : (S.ρ : (Fin τ.rank → ℤ) → _)^[s] '' componentRoots (rootCharHom a) i =
      componentRoots (rootCharHom a) i)
    (hmin : ∀ k, 0 < k → k < s →
      (S.ρ : (Fin τ.rank → ℤ) → _)^[k] '' componentRoots (rootCharHom a) i ≠
        componentRoots (rootCharHom a) i)
    {C : Type*} [Group C] (θ : C →* ModGL τ L)
    (hθS : ∀ c, θ c ∈ rootSpan τ L (componentRoots (rootCharHom a) i))
    (hθfix : ∀ c, iterHom S.D.step s (θ c) = θ c)
    (hθY : ∀ g g' : ModGL τ L, g ∈ rootSpan τ L (componentRoots (rootCharHom a) i) →
      g' ∈ rootSpan τ L (componentRoots (rootCharHom a) i) →
      iterHom S.D.step s g * g⁻¹ ∈ (outerOrbitFamily S hT i hs hmin).Z →
      iterHom S.D.step s g' * g'⁻¹ ∈ (outerOrbitFamily S hT i hs hmin).Z → ⁅g, g'⁆ ∈ θ.range)
    (hθZ : ∀ c, θ c ∈ (outerOrbitFamily S hT i hs hmin).Z → c ∈ Subgroup.center C)
    (hperf : Group.IsPerfect C)
    {y : ModGL τ L}
    (hyZ : y ∈ torusGroup τ L ⊔ rootSpan τ L (kernelRoots (rootCharHom a)))
    (hyF : S.D.step y = y)
    (hyStab : MulAut.conj y ∈ CFSG.GroupActions.subgroupStabAut
      (rationalComponent S.ρ S.Γ (rootCharHom a) i))
    (α : MulAut C) (hα : α ∈ inner C)
    (hθα : ∀ c, θ (α c) = y * θ c * y⁻¹) :
    centerQuotientHom ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i)
        (CFSG.GroupActions.subgroupStabRestrict
          (rationalComponent S.ρ S.Γ (rootCharHom a) i)
          ⟨MulAut.conj y, hyStab⟩) ∈
      inner (↥(rationalComponent S.ρ S.Γ (rootCharHom a) i) ⧸
        Subgroup.center ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i)) := by
  classical
  set R := rationalComponent S.ρ S.Γ (rootCharHom a) i with hR
  obtain ⟨f, hle, hker, hperf_le, hfα⟩ := exists_norm_hom_of_hom_T S hT i hs hmin θ
    hθS hθfix hθY hθZ hyZ hyF hθα
  have hfr : f.range = R := le_antisymm (hperf_le hperf) hle
  let π : C →* R := f.codRestrict R fun c => by
    rw [← hfr]
    exact ⟨c, rfl⟩
  have hπsurj : Function.Surjective π := by
    intro r
    have hr : (r : ModGL τ L) ∈ f.range := by
      rw [hfr]
      exact r.2
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, Subtype.ext hc⟩
  have hπker : π.ker ≤ Subgroup.center C := by
    intro c hc
    apply hker
    have hc' : f c = 1 := by
      simpa [π] using congrArg Subtype.val hc
    exact MonoidHom.mem_ker.mpr hc'
  let γ : MulAut R := CFSG.GroupActions.subgroupStabRestrict R ⟨MulAut.conj y, hyStab⟩
  have hαγ : ∀ c, γ (π c) = π (α c) := by
    intro c
    apply Subtype.ext
    change ((CFSG.GroupActions.subgroupStabRestrict R ⟨MulAut.conj y, hyStab⟩)
      (π c) : ModGL τ L) = ((π (α c) : R) : ModGL τ L)
    rw [CFSG.GroupActions.subgroupStabRestrict_apply]
    change (MulAut.conj y) ((π c : R) : ModGL τ L) = ((π (α c) : R) : ModGL τ L)
    rw [MulAut.conj_apply]
    exact (hfα c).symm
  change centerQuotientHom R
      (CFSG.GroupActions.subgroupStabRestrict R ⟨MulAut.conj y, hyStab⟩) ∈
    inner (R ⧸ Subgroup.center R)
  exact centerQuotientHom_mem_inner_of_central_surjection π hπsurj hπker hα hαγ

end NormTransfer

end CFSG.LocalAnalysis.GLTheoremA.T171Sh

end
