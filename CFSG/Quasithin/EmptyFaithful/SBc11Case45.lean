module

public import CFSG.Quasithin.EmptyFaithful.SBc11Ctx
public import CFSG.Quasithin.Background.C4Defs
public import CFSG.Quasithin.EmptyFaithful.SBc8V2

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped commutatorElement

namespace SBc11

section Ctx

variable {G : Type} [Group G] [Finite G] {T Mc M V₁ V₂ Yp I L : Subgroup G} {t : G}

private theorem exists_omegaOneCenter_not_central (h113 : StageLemma14113)
    (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) :
    ∃ w : G, w ∈ omegaOneCenterOf (Sgp153 T V₁) ∧ w ∉ centerOf I := by
  have c25 : Ctx15325L T Mc M V₁ V₂ Yp I L t := c.toCtx15328.toCtx15327.toCtx15325L
  have hyp : Hyp15310 G T Mc M V₁ V₂ Yp t := c25.ctx.hyp
  obtain ⟨-, -, -, -, hsyl, -⟩ := ctx_basic c
  have hYI : Yp ≤ I := c.c27.Yp_le.trans (ctx_basic c).2.1
  have hSM : Sgp153 T V₁ ≤ M ⊓ I := le_inf (inf_le_right.trans c.c29.norm_le) hsyl.1
  obtain ⟨-, -, hMN, hV₂card, hV₂fix⟩ := SBc8.V₂_facts h113 c.toCtx15330
  obtain ⟨w, hwV, hw1, hwfix⟩ := s8_exists_fixed hsyl.2.1 (hSM.trans hMN)
    (by rw [hV₂card]; exact ⟨2, rfl⟩)
  refine ⟨w, ?_, fun hwc => ?_⟩
  · rw [(SzC4.s8_omegaOneCenter c).1]
    refine ⟨hyp.decomp.le₂ hwV, Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩
    have := hwfix s hs
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  · obtain ⟨y, hy, hne⟩ := hV₂fix w hwV hw1
    have hcomm : y * w = w * y := Subgroup.mem_centralizer_iff.mp hwc.2 y (hYI hy)
    exact hne (by rw [hcomm, mul_inv_cancel_right])

theorem not_isC134Case5 (h113 : StageLemma14113) (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) :
    ¬ IsC134Case5 I (Sgp153 T V₁) L := by
  intro h5
  obtain ⟨w, hwZ, hwI⟩ := exists_omegaOneCenter_not_central h113 c
  obtain ⟨-, -, -, -, hsyl, -⟩ := ctx_basic c
  exact hwI ((h5.2 (Sgp153 T V₁) hsyl le_rfl).1 hwZ)

end Ctx

end SBc11

end CFSG.Quasithin
