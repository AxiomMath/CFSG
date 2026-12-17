module

public import CFSG.Quasithin.Background.E1Sections
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open scoped Pointwise

public theorem cfPush {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) {L : Type} [Group L] (N M : Subgroup X) (hNM : N ≤ M)
    (hN : (N.subgroupOf M).Normal) (hNs : N.IsSubnormal) (hMs : M.IsSubnormal)
    (hs : IsSimpleGroup (M ⧸ N.subgroupOf M)) (e : (M ⧸ N.subgroupOf M) ≃* L)
    (hker : ∀ m ∈ M, f m ∈ N.map f → m ∈ N) : E1.IsCompositionFactor Y L := by
  have := hN
  have := hs
  have hnorm : ((N.map f).subgroupOf (M.map f)).Normal :=
    normalMapSubgroupOf f M N hNM hN
  have := hnorm
  let g : ↥M →* ↥(M.map f) :=
    (f.comp M.subtype).codRestrict (M.map f) (fun m => Subgroup.mem_map_of_mem f m.2)
  let Θ : ↥M →* ↥(M.map f) ⧸ (N.map f).subgroupOf (M.map f) :=
    (QuotientGroup.mk' ((N.map f).subgroupOf (M.map f))).comp g
  have hΘsurj : Function.Surjective Θ := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective ((N.map f).subgroupOf (M.map f)) q
    obtain ⟨m, hm, hfm⟩ := Subgroup.mem_map.mp y.2
    refine ⟨⟨m, hm⟩, ?_⟩
    have hgm : g ⟨m, hm⟩ = y := Subtype.ext hfm
    rw [← hy]
    show QuotientGroup.mk' _ (g ⟨m, hm⟩) = QuotientGroup.mk' _ y
    rw [hgm]
  have hΘker : Θ.ker = N.subgroupOf M := by
    ext x
    rw [MonoidHom.mem_ker]
    show QuotientGroup.mk' _ (g x) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf]
    constructor
    · intro h1
      exact hker x.1 x.2 h1
    · intro h1
      exact Subgroup.mem_map_of_mem f h1
  let Ψ : (↥M ⧸ N.subgroupOf M) ≃* (↥(M.map f) ⧸ (N.map f).subgroupOf (M.map f)) :=
    (QuotientGroup.quotientMulEquivOfEq hΘker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective Θ hΘsurj)
  have hsimp : IsSimpleGroup (↥(M.map f) ⧸ (N.map f).subgroupOf (M.map f)) :=
    Ψ.symm.isSimpleGroup
  unfold E1.IsCompositionFactor
  exact ⟨N.map f, M.map f, hnorm, Subgroup.map_mono hNM, hNs.map hf, hMs.map hf, hsimp,
    ⟨Ψ.symm.trans e⟩⟩

end CFSG.LocalAnalysis.WeakClosure81
