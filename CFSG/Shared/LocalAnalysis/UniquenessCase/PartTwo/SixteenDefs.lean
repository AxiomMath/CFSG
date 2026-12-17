module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs15
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem nonempty_lStar_equiv_lBar (D : Data G) (h1217 : R1217 D) {V₀ V L : Subgroup G}
    (h : Hyp151 D V₀ V L) (hV : IsElemAbelian 2 V) :
    Nonempty (↥(lStar D.M V₀ V hV L) ≃* ↥(lBar V₀ V hV L)) := by
  have hMs : D.M ≤ stabTil V₀ V :=
    le_stabTil h.hyp125.pairFacts.le_normalizer h.hyp125.pairFacts.le_normalizer₀
  have hLs : L ≤ stabTil V₀ V := h.le.trans hMs
  have hLs₁ : L ≤ stabTil (v1Sub D.M V₀ V hV L) V :=
    h.le.trans (s15_Three_M_le_stabTil_star h)
  let ψ₀ : ↥L →* MulAut (Vtil V₀ V hV) := (actTil V₀ V hV).comp (Subgroup.inclusion hLs)
  let ψ₁ : ↥L →* MulAut (Vtil (v1Sub D.M V₀ V hV L) V hV) :=
    (actTil (v1Sub D.M V₀ V hV L) V hV).comp (Subgroup.inclusion hLs₁)
  have hr₀ : ψ₀.range = barSub V₀ V hV L := by
    ext φ
    rw [MonoidHom.mem_range, mem_barSub]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Subgroup.inclusion hLs x, x.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
  have hr₁ : ψ₁.range = barSub (v1Sub D.M V₀ V hV L) V hV L := by
    ext φ
    rw [MonoidHom.mem_range, mem_barSub]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Subgroup.inclusion hLs₁ x, x.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
  have hker₀ : ψ₀.ker = (F11.CTilde D.M V₀ V).subgroupOf L := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [mem_cTilde_iff hV h.hyp125.pairFacts.le_normalizer]
    constructor
    · intro hx
      exact ⟨h.le x.2, hLs x.2,
        by simpa [ψ₀, MonoidHom.comp_apply, Subgroup.inclusion] using hx⟩
    · rintro ⟨-, hh, h1⟩
      simpa [ψ₀, MonoidHom.comp_apply, Subgroup.inclusion] using h1
  have hker₁ : ψ₁.ker = (F11.CTilde D.M (v1Sub D.M V₀ V hV L) V).subgroupOf L := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [mem_cTilde_iff hV h.hyp125.pairFacts.le_normalizer]
    constructor
    · intro hx
      exact ⟨h.le x.2, hLs₁ x.2,
        by simpa [ψ₁, MonoidHom.comp_apply, Subgroup.inclusion] using hx⟩
    · rintro ⟨-, hh, h1⟩
      simpa [ψ₁, MonoidHom.comp_apply, Subgroup.inclusion] using h1
  have hker : ψ₀.ker = ψ₁.ker := by
    rw [hker₀, hker₁, ← fifteen_two_cent D h1217 h hV]
  exact ⟨(MulEquiv.subgroupCongr hr₁).symm.trans
    ((QuotientGroup.quotientKerEquivRange ψ₁).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
        ((QuotientGroup.quotientKerEquivRange ψ₀).trans (MulEquiv.subgroupCongr hr₀))))⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21
