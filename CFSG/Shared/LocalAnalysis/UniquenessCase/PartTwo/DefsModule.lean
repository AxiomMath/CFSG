module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Index

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c1_barSub_sylow {M T V₀ V : Subgroup G} {hV : IsElemAbelian 2 V}
    (hM : M ≤ stabTil V₀ V) (hT : IsSylowIn 2 T M) :
    IsSylowIn 2 (barSub V₀ V hV T) (barSub V₀ V hV M) := by
  let S := stabTil V₀ V
  let F : ↥S →* MulAut (Vtil V₀ V hV) := actTil V₀ V hV
  have hT'p : IsPGroup 2 (T.subgroupOf S) := hT.isPGroup.comap_subtype
  refine ⟨barSub_mono V₀ V hV hT.le, ?_, ?_⟩
  · show IsPGroup 2 ((T.subgroupOf S).map F)
    exact hT'p.map F
  · change ¬ 2 ∣ ((T.subgroupOf S).map F).relIndex ((M.subgroupOf S).map F)
    intro hdvd
    have hdvd' : 2 ∣ (T.subgroupOf S).relIndex (M.subgroupOf S) :=
      hdvd.trans (relIndex_map_dvd_relIndex F (T.subgroupOf S) (M.subgroupOf S))
    rw [Subgroup.relIndex_subgroupOf hM] at hdvd'
    exact hT.not_dvd_relIndex hdvd'

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16c11_v1_commSub_commSub {A : Subgroup (MulAut W)} (hperf : ⁅A, A⁆ = A)
    {Y : Subgroup W} (hY : StableUnder A Y) : commSub (commSub Y A) A = commSub Y A := by
  have : Group.IsPerfect ↥A := Subgroup.isPerfect_iff.mpr hperf
  apply le_antisymm
  · exact commSub_le_of_invariant fun l hl r hr => s16t3_stableUnder_commSub hY l hl r hr
  · refine (Subgroup.closure_le (commSub (commSub Y A) A)).mpr ?_
    rintro _ ⟨x, hx, s, hs, rfl⟩
    set R := commSub Y A with hR
    set E := commSub R A with hE
    let Ψ : ↥A →* W ⧸ E :=
      { toFun := fun y => QuotientGroup.mk (((y : MulAut W) s) * s⁻¹)
        map_one' := by simp
        map_mul' := fun y z => by
          show (QuotientGroup.mk ((((y * z : ↥A)) : MulAut W) s * s⁻¹) : W ⧸ E) =
            QuotientGroup.mk (((y : MulAut W) s) * s⁻¹) *
              QuotientGroup.mk (((z : MulAut W) s) * s⁻¹)
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          have hc : ((z : MulAut W) s * s⁻¹ : W) ∈ R :=
            Subgroup.subset_closure ⟨z, z.2, s, hs, rfl⟩
          have hgen : ((y : MulAut W) ((z : MulAut W) s * s⁻¹)) *
              ((z : MulAut W) s * s⁻¹)⁻¹ ∈ E :=
            Subgroup.subset_closure ⟨y, y.2, _, hc, rfl⟩
          have e0 : (((y * z : ↥A)) : MulAut W) s = (y : MulAut W) ((z : MulAut W) s) :=
            rfl
          have e1 : (((y * z : ↥A)) : MulAut W) s =
              (y : MulAut W) ((z : MulAut W) s * s⁻¹) * (y : MulAut W) s := by
            rw [e0, map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [e1, comm_ident]
          exact E.inv_mem hgen }
    have hker : Ψ.ker = ⊤ := by
      have := Group.Abelianization.commutator_le_ker Ψ
      rw [Group.IsPerfect.commutator_eq_top] at this
      exact top_le_iff.mp this
    have h1 : Ψ ⟨x, hx⟩ = 1 := by
      have : (⟨x, hx⟩ : ↥A) ∈ Ψ.ker := hker ▸ Subgroup.mem_top _
      exact this
    exact (QuotientGroup.eq_one_iff _).mp h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement

public theorem w16g_stableUnder_range {W : Type} [CommGroup W]
    {G : Subgroup (MulAut W)} {V₀ : Subgroup W}
    (σ : G →* MulAut ↥V₀)
    (hσ : ∀ (x : G) (u : ↥V₀), ((σ x) u : W) = (x : MulAut W) (u : W))
    (U : Subgroup ↥V₀) :
    StableUnder σ.range U ↔ StableUnder G (U.map V₀.subtype) := by
  constructor
  · intro hstable x hx w hw
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hw
    have hmem : σ ⟨x, hx⟩ u ∈ U :=
      hstable _ (MonoidHom.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩) u hu
    exact Subgroup.mem_map.mpr ⟨_, hmem, hσ ⟨x, hx⟩ u⟩
  · intro hstable y hy u hu
    obtain ⟨xg, rfl⟩ := MonoidHom.mem_range.mp hy
    have hmem : (xg : MulAut W) (u : W) ∈ U.map V₀.subtype :=
      hstable xg xg.2 (u : W) (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [← hσ xg u] at hmem
    exact w16gC_mem_map_subtype.mp hmem

end CFSG.LocalAnalysis.WeakClosure81
