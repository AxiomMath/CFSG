module

public import CFSG.LocalAnalysis.StandardType.GGQ2S08Core
public import CFSG.LocalAnalysis.StandardType.GGQ2S08CellBridge
public import CFSG.LocalAnalysis.StandardType.GGQ2S08StabGlueAll
public import CFSG.LocalAnalysis.StandardType.GGQ2S08BigHSmall
public import CFSG.LocalAnalysis.StandardType.GGQ2S08BigCardAut
public import CFSG.LocalAnalysis.StandardType.GGQ2S08BigInputs
public import CFSG.LocalAnalysis.StandardType.GGQTwoGammaXDetDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Matrix TestLin

structure GGQ2S08BigLin {ℓ : ℕ} (s : Fin ℓ → (Vn (ℓ + 1) ≃ₗ[ZMod 3] Vn (ℓ + 1)))
    (Mx : CoxeterMatrix (Fin ℓ)) (xv : Vn (ℓ + 1)) (H : Submodule (ZMod 3) (Vn (ℓ + 1))) :
    Prop where
  hx : xv ≠ 0
  hH : IsCompl H (Submodule.span (ZMod 3) {xv})
  hM : Mx = CoxeterMatrix.A ℓ ∨ Mx = CoxeterMatrix.B ℓ ∨ Mx = ggCoxeterMatrixD ℓ
  srefl : ∀ i, GGLinRefl (s i)
  sH : ∀ i, ∃ h ∈ H, h ≠ 0 ∧ ∀ v, s i v - v ∈ Submodule.span (ZMod 3) {h}
  rel : ∀ i j, i ≠ j → (s i * s j) ^ Mx i j = 1
  dist : ∀ i j, i ≠ j → s i ≠ s j
  ncomm : ∀ i j, i ≠ j → Mx i j ≠ 2 → s i * s j ≠ s j * s i
  Wfix : ∀ v, (∀ w ∈ Subgroup.closure (Set.range s), w v = v) ↔
    v ∈ Submodule.span (ZMod 3) {xv}
  WH : ∀ w ∈ Subgroup.closure (Set.range s), ∀ h ∈ H, w h ∈ H
  WirrH : ∀ U : Submodule (ZMod 3) (Vn (ℓ + 1)), U ≤ H →
    (∀ w ∈ Subgroup.closure (Set.range s), ∀ u ∈ U, w u ∈ U) → U = ⊥ ∨ U = H

end CFSG.StandardType

end

namespace CFSG.StandardType
open CFSG
open TestLin

public theorem ggQ2s08bf3_isRefl_ggLinRefl {n : ℕ} {g : Vn n ≃ₗ[ZMod 3] Vn n}
    (hg : IsRefl g) : GGLinRefl g := by
  obtain ⟨c, a, hac, hv⟩ := hg
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hac
    exact (by decide : (0 : ZMod 3) ≠ 2) hac
  have hdotv : ∀ v, a ⬝ᵥ (v - (a ⬝ᵥ v) • c) = -((a ⬝ᵥ v)) := by
    intro v
    rw [dotProduct_sub, dotProduct_smul, hac]
    exact (by decide : ∀ q : ZMod 3, q - q • (2 : ZMod 3) = -q) (a ⬝ᵥ v)
  have hc_mem : c ∈ ggLinMove g := by
    refine ⟨c, ?_⟩
    show g c - c = c
    rw [hv c, hac]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (by decide : ∀ p : ZMod 3, p - 2 * p - p = p) (c i)
  constructor
  · apply LinearEquiv.ext
    intro v
    change g (g v) = v
    rw [hv v, hv (v - (a ⬝ᵥ v) • c), hdotv]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (by decide : ∀ p q r : ZMod 3, p - q * r - -(q) * r = p)
      (v i) (a ⬝ᵥ v) (c i)
  · have hspan : ggLinMove g = Submodule.span (ZMod 3) {c} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨v, rfl⟩ := hx
        change g v - v ∈ Submodule.span (ZMod 3) {c}
        have hneg : g v - v = -((a ⬝ᵥ v) • c) := by
          rw [hv v]
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          exact (by decide : ∀ p q r : ZMod 3, p - q * r - p = -(q * r))
            (v i) (a ⬝ᵥ v) (c i)
        rw [hneg]
        exact Submodule.neg_mem (Submodule.span (ZMod 3) {c})
          (Submodule.smul_mem (Submodule.span (ZMod 3) {c}) (a ⬝ᵥ v)
            (Submodule.mem_span_singleton_self c))
      · intro x hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.smul_mem (ggLinMove g) t hc_mem
    rw [hspan]
    exact finrank_span_singleton hc0

end CFSG.StandardType
