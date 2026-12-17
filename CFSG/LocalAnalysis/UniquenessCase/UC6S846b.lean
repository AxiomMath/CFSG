module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC6S846

open Subgroup CFSG.Open CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

@[expose] noncomputable def barAut (L : Subgroup G) : MulAut ↥L →* MulAut (Bar2 L) where
  toFun φ := QuotientGroup.congr (CFSG.pCore 2 ↥L) (CFSG.pCore 2 ↥L) φ
    (CFSG.pCore_map_iso 2 φ)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  map_mul' φ ψ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl

@[expose] noncomputable def rhoL (L : Subgroup G) : ↥(normalizer (L : Set G)) →* MulAut (Bar2 L) :=
  (barAut L).comp (Subgroup.normalizerMonoidHom L)

omit [Finite G] in
theorem rhoL_mk (L : Subgroup G) (m : ↥(normalizer (L : Set G))) (x : ↥L) :
    rhoL L m (QuotientGroup.mk x) = QuotientGroup.mk (Subgroup.normalizerMonoidHom L m x) := rfl

omit [Finite G] in
theorem rhoL_inner (L : Subgroup G) (l : G) (hl : l ∈ L) :
    rhoL L ⟨l, Subgroup.le_normalizer hl⟩ = MulAut.conj (QuotientGroup.mk (⟨l, hl⟩ : ↥L) : Bar2 L) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H x =>
    rw [rhoL_mk]
    show QuotientGroup.mk (Subgroup.normalizerMonoidHom L ⟨l, _⟩ x) = _
    have : Subgroup.normalizerMonoidHom L ⟨l, Subgroup.le_normalizer hl⟩ x = ⟨l, hl⟩ * x * ⟨l, hl⟩⁻¹ := by
      apply Subtype.ext
      simp
    rw [this]
    simp [MulAut.conj_apply]

omit [Finite G] in
theorem rhoL_fix_iff (L : Subgroup G) (m : ↥(normalizer (L : Set G))) (x : ↥L) :
    rhoL L m (QuotientGroup.mk x) = QuotientGroup.mk x ↔
      (m : G) * (x : G) * (m : G)⁻¹ * (x : G)⁻¹ ∈ pCoreOf 2 L := by
  rw [rhoL_mk, QuotientGroup.eq_iff_div_mem]
  have hcoe : (((Subgroup.normalizerMonoidHom L m x) / x : ↥L) : G) =
      (m : G) * (x : G) * (m : G)⁻¹ * (x : G)⁻¹ := by
    rw [Subgroup.coe_div, actN_mk_coe, div_eq_mul_inv]
  constructor
  · intro h
    exact ⟨_, h, hcoe⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = (Subgroup.normalizerMonoidHom L m x) / x := Subtype.ext (by
      rw [hcoe]; exact hyx)
    rw [← this]
    exact hy

end CFSG.LocalAnalysis.UniquenessCase.UC6S846
