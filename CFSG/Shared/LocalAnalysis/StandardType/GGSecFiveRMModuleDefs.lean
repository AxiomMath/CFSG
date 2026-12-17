module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveRMModuleDefs
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType

public lemma ggLinMove_smul_involution
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (r : V ≃ₗ[ZMod p] V) (hr : r * r = 1) :
    ∀ x ∈ ggLinMove r, r x = -x := by
  rintro x ⟨v, rfl⟩
  have hr' : r (r v) = v := by
    have h := congrArg (fun e : V ≃ₗ[ZMod p] V => e v) hr
    simpa [mul_apply_eq_comp] using h
  show r (r v - v) = -(r v - v)
  rw [map_sub, hr']
  abel

end CFSG.StandardType

namespace CFSG.StandardType

public lemma apply_eq_neg_of_mem_move
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (a : V ≃ₗ[ZMod p] V) (ha : a * a = 1) {w : V} (hw : w ∈ ggLinMove a) :
    (a : V →ₗ[ZMod p] V) w = -w := by
  rcases hw with ⟨v, hv⟩
  rw [← hv]
  have hφφ : (a : V →ₗ[ZMod p] V) ((a : V →ₗ[ZMod p] V) v) = v := by
    have h : (a * a) v = (1 : V ≃ₗ[ZMod p] V) v := congrArg (fun e => e v) ha
    rw [mul_apply_eq_comp] at h
    simpa using h
  change (a : V →ₗ[ZMod p] V) ((((a : V →ₗ[ZMod p] V) - LinearMap.id : V →ₗ[ZMod p] V)) v) =
    -((((a : V →ₗ[ZMod p] V) - LinearMap.id : V →ₗ[ZMod p] V)) v)
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hφφ, neg_sub]

end CFSG.StandardType
